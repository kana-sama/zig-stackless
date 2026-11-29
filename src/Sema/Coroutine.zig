//! Split the typed function at suspension points. The original function and its
//! arguments have already passed normal semantic analysis. Backends receive
//! ordinary AIR and have no coroutine-specific ABI to implement.
const std = @import("std");
const Sema = @import("../Sema.zig");
const Zcu = @import("../Zcu.zig");
const Air = @import("../Air.zig");
const Type = @import("../Type.zig");
const Inst = Air.Inst;
const Index = Inst.Index;
const PoolIndex = @import("../InternPool.zig").Index;
const Ref = Inst.Ref;
const Body = std.ArrayList(Index);
const Pass = @This();

sema: *Sema,
block: *Sema.Block,
source: Zcu.LazySrcLoc,
states: std.ArrayList(State) = .empty,
targets: std.AutoHashMapUnmanaged(Index, usize) = .empty,
switch_selectors: std.AutoHashMapUnmanaged(Index, Index) = .empty,
break_counts: std.AutoHashMapUnmanaged(Index, u32) = .empty,
pc: usize = 0,
dispatch: Index = undefined,
aliases: std.AutoHashMapUnmanaged(Index, Ref) = .empty,
definitions: std.AutoHashMapUnmanaged(Index, usize) = .empty,
spills: std.AutoArrayHashMapUnmanaged(Index, Slot) = .empty,
storage_len: u64 = 0,
storage_align: u64 = 1,
frames: std.AutoArrayHashMapUnmanaged(Zcu.InlineReferenceFrame.Index, struct { offset: u64, handle: Ref = .none, link: Ref = .none }) = .empty,

const State = struct {
    body: Body = .empty,
    end: union(enum) {
        unreachable_state,
        terminated,
        jump: struct { to: usize, merge: ?Index = null, value: Ref = .none },
        branch: struct { test_ref: Ref, kind: enum { boolean, is_err, is_err_ptr }, yes: usize, no: usize },
        suspend_point: struct { value: Ref, next: usize, owner: Zcu.InlineReferenceFrame.Index },
        choice: struct { inst: Index, input: Ref, prongs: []usize, other: ?usize },
    } = .unreachable_state,
};
const Slot = struct {
    offset: u64 = 0,
    ptr: Ref = .none,
    address_taken: bool,
    escaped: bool = false,
    persistent: bool = false,
    size: u64,
    alignment: u64,
    uses: std.ArrayList(usize) = .empty,
};

fn air(p: *Pass) Air {
    return .{ .instructions = p.sema.air_instructions.slice(), .extra = p.sema.air_extra };
}

pub fn lower(sema: *Sema, block: *Sema.Block) Zcu.SemaError!void {
    var size: u64 = 0;
    if (sema.coroutine_yields.count() != 0 or sema.coroutine_frame_refs.count() != 0) {
        var p: Pass = .{ .sema = sema, .block = block, .source = if (sema.coroutine_yields.count() > 0) sema.coroutine_yields.values()[0].src else block.nodeOffset(.zero) };
        _ = try p.newState();
        for (sema.air_instructions.items(.tag), sema.air_instructions.items(.data)) |tag, d| if (tag == .br) {
            const entry = try p.break_counts.getOrPut(sema.arena, d.br.block_inst);
            if (!entry.found_existing) entry.value_ptr.* = 0;
            entry.value_ptr.* += 1;
        };
        // A labeled switch feeds its new selector back into the dispatch
        // block. Give it an SSA merge slot of the selector's actual type.
        for (0..sema.air_instructions.len) |n| {
            const i: Index = @fromBackingInt(@intCast(n));
            const ir = p.air();
            if (ir.instructions.items(.tag)[n] != .loop_switch_br) continue;
            const ty = ir.typeOf(ir.unwrapSwitch(i).operand, &sema.pt.zcu.intern_pool);
            const slot: Index = @fromBackingInt(@intCast(sema.air_instructions.len));
            try sema.air_instructions.append(sema.gpa, .{ .tag = .load, .data = .{ .ty_op = .{ .ty = ty, .operand = .none } } });
            try p.switch_selectors.put(sema.arena, i, slot);
            try p.definitions.put(sema.arena, slot, std.math.maxInt(usize));
            try p.reserve(slot);
        }
        try p.flatten(block.instructions.items[4..]);
        try p.analyze();
        try p.layout();
        try p.emit();
        size = p.storage_len + (p.storage_align -| Type.usize.abiAlignment(sema.pt.zcu).toByteUnits().?);
    }
    const zcu = sema.pt.zcu;
    var members: std.AutoArrayHashMapUnmanaged(PoolIndex, void) = .empty;
    var owners: std.ArrayList(Zcu.InlineReferenceFrame.Index) = .empty;
    for (sema.coroutine_yields.values()) |site| try owners.append(sema.arena, site.owner);
    for (sema.coroutine_frame_refs.values()) |site| try owners.append(sema.arena, site.id);
    // Inline call chains run from the suspension back to the entry that owns the frame.
    var chain: std.ArrayList(PoolIndex) = .empty;
    for (owners.items) |owner| {
        chain.clearRetainingCapacity();
        var frame = owner.toOptional();
        while (frame.unwrap()) |idx| {
            const call = idx.ptr(zcu);
            if (!sema.isCoroutineSupport(call.callee)) try chain.append(sema.arena, call.callee);
            frame = call.parent;
        }
        var i = chain.items.len;
        while (i > 0) {
            i -= 1;
            try members.put(sema.arena, chain.items[i], {});
        }
    }
    const overhead = if (members.count() > 0) sema.coroutineFrameOverhead(block) catch |err| switch (err) {
        error.ComptimeBreak, error.ComptimeReturn => unreachable,
        else => |e| return e,
    } else 0;
    const owned = try sema.gpa.dupe(PoolIndex, members.keys());
    errdefer sema.gpa.free(owned);
    const slot = try zcu.coroutine_layouts.getOrPut(sema.gpa, sema.func_index);
    if (slot.found_existing) sema.gpa.free(slot.value_ptr.members);
    slot.value_ptr.* = .{ .storage = size, .allocation = size + overhead, .members = owned };
}

fn newState(p: *Pass) !usize {
    const n = p.states.items.len;
    try p.states.append(p.sema.arena, .{});
    return n;
}

fn record(p: *Pass, i: Index) !void {
    try p.definitions.put(p.sema.arena, i, p.pc);
    try p.states.items[p.pc].body.append(p.sema.arena, i);
}

fn flatten(p: *Pass, body: []const Index) Zcu.SemaError!void {
    const ir = p.air();
    for (body) |i| {
        const ins = ir.instructions.get(@backingInt(i));
        switch (ins.tag) {
            .block, .dbg_inline_block => {
                const pos = ins.data.ty_pl.payload;
                const start, const len = if (ins.tag == .block) blk: {
                    const ex = ir.extraData(Air.Block, pos);
                    break :blk .{ ex.end, ex.data.body_len };
                } else blk: {
                    const ex = ir.extraData(Air.DbgInlineBlock, pos);
                    break :blk .{ ex.end, ex.data.body_len };
                };
                const seq: []const Index = @ptrCast(ir.extra.items[start..][0..len]);
                if (seq.len != 0 and p.break_counts.get(i) == 1) {
                    const end = ir.instructions.get(@backingInt(seq[seq.len - 1]));
                    if (end.tag == .br and end.data.br.block_inst == i) {
                        try p.flatten(seq[0 .. seq.len - 1]);
                        try p.aliases.put(p.sema.arena, i, end.data.br.operand);
                        continue;
                    }
                }
                const join = try p.newState();
                try p.targets.put(p.sema.arena, i, join);
                try p.flatten(seq);
                p.pc = join;
            },
            .br => {
                const br = ins.data.br;
                const ty = ir.typeOfIndex(br.block_inst, &p.sema.pt.zcu.intern_pool);
                const has_value = ty.hasRuntimeBits(p.sema.pt.zcu);
                if (has_value) {
                    try p.reserve(br.block_inst);
                    try p.definitions.put(p.sema.arena, br.block_inst, std.math.maxInt(usize));
                }
                p.states.items[p.pc].end = .{ .jump = .{ .to = p.targets.get(br.block_inst).?, .merge = if (has_value) br.block_inst else null, .value = br.operand } };
                return;
            },
            .loop => {
                const next = try p.newState();
                try p.targets.put(p.sema.arena, i, next);
                p.states.items[p.pc].end = .{ .jump = .{ .to = next } };
                p.pc = next;
                try p.flatten(ir.unwrapBlock(i).body);
                return;
            },
            .repeat => {
                p.states.items[p.pc].end = .{ .jump = .{ .to = p.targets.get(ins.data.repeat.loop_inst).? } };
                return;
            },
            .cond_br => {
                const cond = ir.unwrapCondBr(i);
                const yes = try p.newState();
                const no = try p.newState();
                p.states.items[p.pc].end = .{ .branch = .{ .test_ref = cond.condition, .kind = .boolean, .yes = yes, .no = no } };
                p.pc = yes;
                try p.flatten(cond.then_body);
                p.pc = no;
                try p.flatten(cond.else_body);
                return;
            },
            .@"try", .try_cold, .try_ptr, .try_ptr_cold => {
                const ptr = ins.tag == .try_ptr or ins.tag == .try_ptr_cold;
                const input, const errors = if (ptr) blk: {
                    const u = ir.unwrapTryPtr(i);
                    break :blk .{ u.error_union_ptr, u.else_body };
                } else blk: {
                    const u = ir.unwrapTry(i);
                    break :blk .{ u.error_union, u.else_body };
                };
                const yes = try p.newState();
                const no = try p.newState();
                p.states.items[p.pc].end = .{ .branch = .{ .test_ref = input, .kind = if (ptr) .is_err_ptr else .is_err, .yes = yes, .no = no } };
                p.pc = yes;
                try p.flatten(errors);
                p.pc = no;
                const ty = ir.typeOfIndex(i, &p.sema.pt.zcu.intern_pool);
                p.sema.air_instructions.set(@backingInt(i), .{ .tag = if (ptr) .unwrap_errunion_payload_ptr else .unwrap_errunion_payload, .data = .{ .ty_op = .{ .ty = ty, .operand = input } } });
                try p.record(i);
            },
            .switch_dispatch => {
                const transfer = ins.data.br;
                p.states.items[p.pc].end = .{ .jump = .{ .to = p.targets.get(transfer.block_inst).?, .merge = p.switch_selectors.get(transfer.block_inst).?, .value = transfer.operand } };
                return;
            },
            .loop_switch_br, .switch_br => {
                const choice = ir.unwrapSwitch(i);
                const input = if (p.switch_selectors.get(i)) |slot| in: {
                    const next = try p.newState();
                    p.states.items[p.pc].end = .{ .jump = .{ .to = next, .merge = slot, .value = choice.operand } };
                    try p.targets.put(p.sema.arena, i, next);
                    p.pc = next;
                    break :in slot.toRef();
                } else choice.operand;
                const prongs = try p.sema.arena.alloc(usize, choice.cases_len);
                const origin = p.pc;
                var it = choice.iterateCases();
                while (it.next()) |prong| {
                    p.pc = try p.newState();
                    prongs[prong.idx] = p.pc;
                    try p.flatten(prong.body);
                }
                const other_body = it.elseBody();
                const other = if (other_body.len != 0) try p.newState() else null;
                if (other) |n| {
                    p.pc = n;
                    try p.flatten(other_body);
                }
                p.states.items[origin].end = .{ .choice = .{ .inst = i, .input = input, .prongs = prongs, .other = other } };
                return;
            },
            .dbg_stmt, .dbg_empty_stmt, .dbg_var_ptr, .dbg_var_val, .dbg_arg_inline => {},
            else => {
                if (p.sema.coroutine_yields.get(i)) |site| {
                    const next = try p.newState();
                    p.states.items[p.pc].end = .{ .suspend_point = .{ .value = ins.data.ty_op.operand, .next = next, .owner = site.owner } };
                    p.pc = next;
                }
                try p.record(i);
                switch (ins.tag) {
                    .ret, .ret_safe, .ret_load, .unreach, .trap => {
                        p.states.items[p.pc].end = .terminated;
                        return;
                    },
                    else => {},
                }
            },
        }
    }
}

fn resolve(p: *Pass, initial: Ref) Ref {
    var r = initial;
    while (r.toIndexAllowNone()) |i| r = p.aliases.get(i) orelse break;
    return r;
}

/// Follow address calculations without treating a derived pointer as an
/// escape. A use of the derived pointer keeps its backing allocation alive.
fn baseAllocation(p: *Pass, start: Ref) ?Index {
    var r = start;
    while (p.resolve(r).toIndexAllowNone()) |i| {
        const ins = p.sema.air_instructions.get(@backingInt(i));
        r = switch (ins.tag) {
            .alloc => return i,
            .ptr_cast, .addrspace_cast, .array_to_slice, .slice_ptr, .struct_field_ptr_index_0, .struct_field_ptr_index_1, .struct_field_ptr_index_2, .struct_field_ptr_index_3, .ptr_slice_len_ptr, .ptr_slice_ptr_ptr, .optional_payload_ptr, .optional_payload_ptr_set, .unwrap_errunion_payload_ptr, .errunion_payload_ptr_set => ins.data.ty_op.operand,
            .ptr_elem_ptr, .ptr_add, .ptr_sub, .slice_elem_ptr, .slice, .struct_field_ptr, .field_parent_ptr => @fromBackingInt(p.sema.air_extra.items[ins.data.ty_pl.payload]),
            else => return null,
        };
    }
    return null;
}

fn forwardsAddress(tag: Inst.Tag) bool {
    return switch (tag) {
        .ptr_cast, .addrspace_cast, .array_to_slice, .slice_ptr, .struct_field_ptr_index_0, .struct_field_ptr_index_1, .struct_field_ptr_index_2, .struct_field_ptr_index_3, .ptr_slice_len_ptr, .ptr_slice_ptr_ptr, .optional_payload_ptr, .optional_payload_ptr_set, .unwrap_errunion_payload_ptr, .errunion_payload_ptr_set, .ptr_elem_ptr, .ptr_add, .ptr_sub, .slice_elem_ptr, .slice, .struct_field_ptr, .field_parent_ptr => true,
        else => false,
    };
}

fn reserve(p: *Pass, i: Index) !void {
    if (p.spills.contains(i)) return;
    const ir = p.air();
    const zcu = p.sema.pt.zcu;
    const object = ir.instructions.items(.tag)[@backingInt(i)] == .alloc;
    const result = ir.typeOfIndex(i, &zcu.intern_pool);
    const ty = if (object) result.childType(zcu) else result;
    const alignment = if (object) result.ptrAlignment(zcu).toByteUnits().? else ty.abiAlignment(zcu).toByteUnits().?;
    try p.spills.put(p.sema.arena, i, .{ .alignment = alignment, .size = ty.abiSize(zcu), .address_taken = object });
}

fn analyze(p: *Pass) !void {
    const zcu = p.sema.pt.zcu;
    const word = Type.usize.abiSize(zcu);
    for (p.sema.coroutine_frame_refs.keys(), p.sema.coroutine_frame_refs.values()) |i, call| {
        if (!p.sema.coroutine_invocations.contains(call.id)) {
            const ty = p.air().typeOfIndex(i, &zcu.intern_pool);
            try p.aliases.put(p.sema.arena, i, .fromValue(try p.sema.pt.nullValue(ty)));
        } else if (!call.root and !p.frames.contains(call.id)) {
            try p.frames.put(p.sema.arena, call.id, .{ .offset = p.storage_len });
            p.storage_len += 2 * word;
            p.storage_align = Type.usize.abiAlignment(zcu).toByteUnits().?;
        }
    }
    const first_arg: Index = @fromBackingInt(3);
    try p.definitions.put(p.sema.arena, first_arg, 0);
    for (p.states.items, 0..) |state, state_no| {
        var ctx: OperandContext = .{ .pass = p, .state = state_no };
        switch (state.end) {
            .jump => |j| if (j.merge != null) {
                _ = try ctx.remap(j.value);
            },
            .branch => |b| _ = try ctx.remap(b.test_ref),
            .suspend_point => |y| _ = try ctx.remap(y.value),
            .choice => |sw| _ = try ctx.remap(sw.input),
            else => {},
        }
        for (state.body.items) |i| {
            if (p.sema.coroutine_yields.contains(i)) continue;
            const ins = p.sema.air_instructions.get(@backingInt(i));
            if (ins.tag == .alloc) try p.reserve(i);
            var d = ins.data;
            try ctx.visit(ins.tag, &d);
        }
    }
}

/// Back-propagate uses to their definitions. A value needs caller storage
/// only if that path crosses a suspension or the address of a local escapes.
fn layout(p: *Pass) !void {
    const arena = p.sema.arena;
    const preds = try arena.alloc(std.ArrayList(usize), p.states.items.len);
    @memset(preds, .empty);
    for (p.states.items, 0..) |state, n| switch (state.end) {
        .jump => |j| try preds[j.to].append(arena, n),
        .branch => |b| {
            try preds[b.yes].append(arena, n);
            try preds[b.no].append(arena, n);
        },
        .suspend_point => |y| try preds[y.next].append(arena, n),
        .choice => |choice| {
            for (choice.prongs) |idx| try preds[idx].append(arena, n);
            if (choice.other) |idx| try preds[idx].append(arena, n);
        },
        else => {},
    };
    const Physical = struct { offset: u64, size: u64, alignment: u64, live: std.DynamicBitSetUnmanaged };
    var physical: std.ArrayList(Physical) = .empty;
    var work: std.ArrayList(usize) = .empty;
    var live = try std.DynamicBitSetUnmanaged.initEmpty(arena, preds.len);
    var visited = try std.DynamicBitSetUnmanaged.initEmpty(arena, preds.len);
    for (p.spills.keys(), p.spills.values()) |i, *s| {
        live.unsetAll();
        visited.unsetAll();
        const def = p.definitions.get(i).?;
        try work.appendSlice(arena, s.uses.items);
        if (def < preds.len) try work.append(arena, def);
        s.persistent = s.escaped;
        while (work.pop()) |n| {
            if (visited.isSet(n)) continue;
            visited.set(n);
            live.set(n);
            if (n == def) continue;
            for (preds[n].items) |pred| {
                switch (p.states.items[pred].end) {
                    .suspend_point => s.persistent = true,
                    .jump => |j| if (j.merge == i) {
                        live.set(pred);
                        continue;
                    },
                    else => {},
                }
                try work.append(arena, pred);
            }
        }
        if (!s.persistent) continue;
        if (!s.escaped) {
            for (physical.items) |*existing| {
                if (existing.size >= s.size and existing.alignment >= s.alignment and !overlaps(live, existing.live)) {
                    s.offset = existing.offset;
                    existing.live.setUnion(live);
                    break;
                }
            } else {
                s.offset = p.allocStorage(s.size, s.alignment);
                try physical.append(arena, .{ .offset = s.offset, .size = s.size, .alignment = s.alignment, .live = try live.clone(arena) });
            }
        } else {
            s.offset = p.allocStorage(s.size, s.alignment);
        }
    }
}

fn overlaps(a: std.DynamicBitSetUnmanaged, b: std.DynamicBitSetUnmanaged) bool {
    var it = a.iterator(.{});
    while (it.next()) |n| if (b.isSet(n)) return true;
    return false;
}

fn allocStorage(p: *Pass, size: u64, alignment: u64) u64 {
    p.storage_align = @max(p.storage_align, alignment);
    const offset = std.mem.alignForward(u64, p.storage_len, alignment);
    p.storage_len = offset + size;
    return offset;
}

fn add(p: *Pass, body: *Body, tag: Inst.Tag, data: Inst.Data) !Ref {
    const i: Index = @fromBackingInt(@intCast(p.sema.air_instructions.len));
    try p.sema.air_instructions.append(p.sema.gpa, .{ .tag = tag, .data = data });
    try body.append(p.sema.arena, i);
    return i.toRef();
}

fn number(p: *Pass, n: u64) !Ref {
    return .fromValue(try p.sema.pt.intValue(.usize, n));
}

fn emit(p: *Pass) !void {
    const arena = p.sema.arena;
    const zcu = p.sema.pt.zcu;
    const args = p.block.instructions.items[0..4].*;
    var top: Body = .empty;
    try top.appendSlice(arena, &args);
    if (p.spills.count() != 0 or p.frames.count() != 0) {
        const word = Type.usize.abiSize(zcu);
        const word_ptr = try p.sema.pt.singleMutPtrType(.usize);
        var base = try p.add(&top, .int_from_ptr, .{ .ty_op = .{ .ty = .usize, .operand = args[0].toRef() } });
        base = try p.add(&top, .add_wrap, .{ .bin_op = .{ .lhs = base, .rhs = try p.number(2 * word) } });
        if (p.storage_align > Type.usize.abiAlignment(zcu).toByteUnits().?) {
            base = try p.add(&top, .add_wrap, .{ .bin_op = .{ .lhs = base, .rhs = try p.number(p.storage_align - 1) } });
            const a = try p.number(p.storage_align - 1);
            const mask = try p.add(&top, .not, .{ .ty_op = .{ .ty = .usize, .operand = a } });
            base = try p.add(&top, .bit_and, .{ .bin_op = .{ .lhs = base, .rhs = mask } });
        }
        for (p.frames.values()) |*slot| {
            const start = try p.add(&top, .add_wrap, .{ .bin_op = .{ .lhs = base, .rhs = try p.number(slot.offset) } });
            slot.handle = try p.add(&top, .ptr_from_int, .{ .ty_op = .{ .ty = word_ptr, .operand = start } });
            const next = try p.add(&top, .add_wrap, .{ .bin_op = .{ .lhs = start, .rhs = try p.number(word) } });
            slot.link = try p.add(&top, .ptr_from_int, .{ .ty_op = .{ .ty = try p.sema.pt.singleMutPtrType(p.air().typeOfIndex(args[0], &zcu.intern_pool)), .operand = next } });
        }
        for (p.spills.keys(), p.spills.values()) |i, *slot| {
            const r = p.air().typeOfIndex(i, &zcu.intern_pool);
            const ty = if (slot.address_taken) r else try p.sema.pt.singleMutPtrType(r);
            if (!slot.persistent) {
                slot.ptr = try p.add(&top, .alloc, .{ .ty = ty });
                continue;
            }
            const offset = try p.number(slot.offset);
            const addr = try p.add(&top, .add_wrap, .{ .bin_op = .{ .lhs = base, .rhs = offset } });
            slot.ptr = try p.add(&top, .ptr_from_int, .{ .ty_op = .{ .ty = ty, .operand = addr } });
        }
    }
    p.dispatch = @fromBackingInt(@intCast(p.sema.air_instructions.len));
    try p.sema.air_instructions.append(p.sema.gpa, .{ .tag = .loop_switch_br, .data = undefined });
    const cases = try arena.alloc(Body, p.states.items.len);
    for (p.states.items, cases, 0..) |state, *body, n| {
        body.* = .empty;
        if (n == 0) for (p.frames.values()) |slot| {
            _ = try p.add(body, .store, .{ .bin_op = .{ .lhs = slot.link, .rhs = args[0].toRef() } });
        };
        if (n == 0) if (p.spills.get(args[3])) |s| {
            _ = try p.add(body, .store, .{ .bin_op = .{ .lhs = s.ptr, .rhs = args[3].toRef() } });
        };
        var ctx: OperandContext = .{ .pass = p, .state = n, .output = body };
        for (state.body.items) |i| {
            var ins = p.sema.air_instructions.get(@backingInt(i));
            if (p.sema.coroutine_frame_refs.get(i)) |call| {
                if (p.aliases.contains(i)) continue;
                const handle = if (call.root) args[0].toRef() else p.frames.get(call.id).?.handle;
                const ptr_ty = ins.data.ty_op.ty.optionalChild(zcu);
                ins.data.ty_op.operand = try p.add(body, .ptr_cast, .{ .ty_op = .{ .ty = ptr_ty, .operand = handle } });
            } else if (p.sema.coroutine_yields.contains(i)) {
                ins.data.ty_op.operand = args[3].toRef();
            } else if (ins.tag == .alloc) {
                continue;
            } else {
                try ctx.visit(ins.tag, &ins.data);
            }
            p.sema.air_instructions.set(@backingInt(i), ins);
            try body.append(arena, i);
            if (p.spills.get(i)) |slot| {
                _ = try p.add(body, .store, .{ .bin_op = .{ .lhs = slot.ptr, .rhs = i.toRef() } });
            }
        }
        switch (state.end) {
            .terminated => {},
            .unreachable_state => _ = try p.add(body, .unreach, .{ .no_op = {} }),
            .suspend_point => |y| {
                // Only handles on this suspension's caller chain can resume it.
                // A completed child must not silently resume its next sibling.
                for (p.frames.keys(), p.frames.values()) |id, slot| {
                    var current: ?Zcu.InlineReferenceFrame.Index = y.owner;
                    while (current) |frame| : (current = frame.ptr(zcu).parent.unwrap()) {
                        if (id == frame) break;
                    }
                    const max = @as(u64, std.math.maxInt(u64)) >> @as(u6, @intCast(64 - zcu.getTarget().ptrBitWidth()));
                    const status = try p.number(max - @intFromBool(current != null));
                    _ = try p.add(body, .store, .{ .bin_op = .{ .lhs = slot.handle, .rhs = status } });
                }
                const out = try ctx.remap(y.value);
                _ = try p.add(body, .store, .{ .bin_op = .{ .lhs = args[1].toRef(), .rhs = try p.number(y.next) } });
                const result = try p.add(body, .wrap_optional, .{ .ty_op = .{ .ty = p.sema.fn_ret_ty, .operand = out } });
                _ = try p.add(body, .ret, .{ .un_op = result });
            },
            .jump => |j| {
                if (j.merge) |i| {
                    const val = try ctx.remap(j.value);
                    _ = try p.add(body, .store, .{ .bin_op = .{ .lhs = p.spills.get(i).?.ptr, .rhs = val } });
                }
                _ = try p.jump(body, j.to);
            },
            .branch => |b| {
                const test_ref = try ctx.remap(b.test_ref);
                const cond = if (b.kind == .boolean) test_ref else try p.add(body, if (b.kind == .is_err) .is_err else .is_err_ptr, .{ .un_op = test_ref });
                var targets: Body = .empty;
                _ = try p.jump(&targets, b.yes);
                _ = try p.jump(&targets, b.no);
                const extra = try p.sema.addExtra(Air.CondBr{ .then_body_len = 1, .else_body_len = 1, .branch_hints = .{} });
                try p.sema.air_extra.appendSlice(p.sema.gpa, @ptrCast(targets.items));
                _ = try p.add(body, .cond_br, .{ .pl_op = .{ .operand = cond, .payload = extra } });
            },
            .choice => |sw| {
                const ir = p.air();
                const orig = ir.unwrapSwitch(sw.inst);
                const op = try ctx.remap(sw.input);
                // Preserve the original switch cases and ranges; replace only the case bodies.
                var data: std.ArrayList(u32) = .empty;
                try data.appendSlice(arena, &.{ orig.cases_len, @intFromBool(sw.other != null) });
                try data.appendSlice(arena, p.sema.air_extra.items[orig.branch_hints_start..orig.cases_start]);
                var it = orig.iterateCases();
                while (it.next()) |prong| {
                    try data.appendSlice(arena, &.{ @intCast(prong.items.len), @intCast(prong.ranges.len), 1 });
                    try data.appendSlice(arena, @ptrCast(prong.items));
                    for (prong.ranges) |pair| try data.appendSlice(arena, @ptrCast(&pair));
                    var target: Body = .empty;
                    try data.append(arena, @backingInt((try p.jump(&target, sw.prongs[prong.idx])).toIndex().?));
                }
                if (sw.other) |other| {
                    var target: Body = .empty;
                    try data.append(arena, @backingInt((try p.jump(&target, other)).toIndex().?));
                }
                const pos: u32 = @intCast(p.sema.air_extra.items.len);
                try p.sema.air_extra.appendSlice(p.sema.gpa, data.items);
                _ = try p.add(body, .switch_br, .{ .pl_op = .{ .operand = op, .payload = pos } });
            },
        }
    }
    var invalid: Body = .empty;
    _ = try p.add(&invalid, .unreach, .{ .no_op = {} });
    const extra = &p.sema.air_extra;
    const gpa = p.sema.gpa;
    const sw = try p.sema.addExtra(Air.SwitchBr{ .cases_len = @intCast(cases.len), .else_body_len = 1 });
    try extra.appendNTimes(gpa, 0, std.math.divCeil(usize, cases.len + 1, 10) catch unreachable);
    for (cases, 0..) |body, n| {
        _ = try p.sema.addExtra(Air.SwitchBr.Case{ .items_len = 1, .ranges_len = 0, .body_len = @intCast(body.items.len) });
        try extra.append(gpa, @backingInt(try p.number(n)));
        try extra.appendSlice(gpa, @ptrCast(body.items));
    }
    try extra.append(gpa, @backingInt(invalid.items[0]));
    p.sema.air_instructions.set(@backingInt(p.dispatch), .{ .tag = .loop_switch_br, .data = .{ .pl_op = .{ .operand = args[2].toRef(), .payload = sw } } });
    try top.append(arena, p.dispatch);
    p.block.instructions.clearRetainingCapacity();
    try p.block.instructions.appendSlice(gpa, top.items);
}

fn jump(p: *Pass, body: *Body, dest: usize) !Ref {
    return p.add(body, .switch_dispatch, .{ .br = .{ .block_inst = p.dispatch, .operand = try p.number(dest) } });
}

const OperandContext = struct {
    pass: *Pass,
    state: usize,
    output: ?*Body = null,
    address_escapes: bool = true,

    fn remap(c: *OperandContext, original: Ref) !Ref {
        const p = c.pass;
        const r = p.resolve(original);
        const i = r.toIndexAllowNone() orelse return r;
        const def = p.definitions.get(i) orelse return r;
        if (c.output) |body| {
            const slot = p.spills.get(i) orelse return r;
            if (slot.address_taken) return slot.ptr;
            if (def == c.state) return r;
            const ty = p.air().typeOfIndex(i, &p.sema.pt.zcu.intern_pool);
            return p.add(body, .load, .{ .ty_op = .{ .ty = ty, .operand = slot.ptr } });
        }
        if (def != c.state) {
            try p.reserve(i);
            const slot = p.spills.getPtr(i).?;
            if (slot.uses.items.len == 0 or slot.uses.getLast() != c.state) try slot.uses.append(p.sema.arena, c.state);
        }
        if (p.baseAllocation(r)) |base| {
            try p.reserve(base);
            const slot = p.spills.getPtr(base).?;
            slot.escaped = slot.escaped or c.address_escapes;
            if (slot.uses.items.len == 0 or slot.uses.getLast() != c.state) try slot.uses.append(p.sema.arena, c.state);
        }
        return r;
    }

    fn rewriteExtra(c: *OperandContext, start: usize, count: usize) !void {
        for (start..start + count) |idx| {
            const value = try c.remap(@fromBackingInt(c.pass.sema.air_extra.items[idx]));
            if (c.output != null) c.pass.sema.air_extra.items[idx] = @backingInt(value);
        }
    }

    fn visit(c: *OperandContext, tag: Inst.Tag, d: *Inst.Data) Zcu.SemaError!void {
        switch (operandKind(tag)) {
            .none => {},
            .un => d.un_op = try c.remap(d.un_op),
            .typed => {
                c.address_escapes = tag != .load and !forwardsAddress(tag);
                d.ty_op.operand = try c.remap(d.ty_op.operand);
                c.address_escapes = true;
            },
            .bin => {
                c.address_escapes = switch (tag) {
                    .store, .store_safe, .memset, .memset_safe, .memcpy, .memmove => false,
                    else => true,
                };
                d.bin_op.lhs = try c.remap(d.bin_op.lhs);
                c.address_escapes = tag != .memcpy and tag != .memmove;
                d.bin_op.rhs = try c.remap(d.bin_op.rhs);
                c.address_escapes = true;
            },
            .extra_bin, .field, .call, .aggregate => {
                const p = c.pass;
                var start: usize = undefined;
                var count: usize = undefined;
                if (operandKind(tag) == .call) {
                    d.pl_op.operand = try c.remap(d.pl_op.operand);
                    const ex = p.air().extraData(Air.Call, d.pl_op.payload);
                    start = ex.end;
                    count = ex.data.args_len;
                } else {
                    start = d.ty_pl.payload;
                    count = switch (operandKind(tag)) {
                        .field => 1,
                        .aggregate => @intCast(d.ty_pl.ty.arrayLen(p.sema.pt.zcu)),
                        else => 2,
                    };
                }
                for (start..start + count) |idx| {
                    c.address_escapes = idx != start or !forwardsAddress(tag);
                    const new = try c.remap(@fromBackingInt(p.sema.air_extra.items[idx]));
                    if (c.output != null) p.sema.air_extra.items[idx] = @backingInt(new);
                }
                c.address_escapes = true;
            },
            .special => switch (tag) {
                .atomic_load => d.atomic_load.ptr = try c.remap(d.atomic_load.ptr),
                .reduce, .reduce_optimized => d.reduce.operand = try c.remap(d.reduce.operand),
                .prefetch => d.prefetch.ptr = try c.remap(d.prefetch.ptr),
                .wasm_memory_grow => d.pl_op.operand = try c.remap(d.pl_op.operand),
                .atomic_rmw, .select, .mul_add, .legalize_vec_store_elem => {
                    d.pl_op.operand = try c.remap(d.pl_op.operand);
                    try c.rewriteExtra(d.pl_op.payload, if (tag == .atomic_rmw) 1 else 2);
                },
                .cmpxchg_weak, .cmpxchg_strong => try c.rewriteExtra(d.ty_pl.payload, 3),
                .union_init => try c.rewriteExtra(d.ty_pl.payload + std.meta.fieldIndex(Air.UnionInit, "init").?, 1),
                .shuffle_one, .shuffle_two => try c.rewriteExtra(d.ty_pl.payload + d.ty_pl.ty.vectorLen(c.pass.sema.pt.zcu), if (tag == .shuffle_one) 1 else 2),
                .assembly => {
                    const info = c.pass.air().extraData(Air.Asm, d.ty_pl.payload);
                    try c.rewriteExtra(info.end, info.data.inputs_len + info.data.flags.outputs_len);
                },
                else => unreachable,
            },
            .unsupported => return c.pass.sema.fail(c.pass.block, c.pass.source, "unsupported coroutine instruction '{t}'", .{tag}),
        }
    }
};

fn operandKind(tag: Inst.Tag) enum { none, un, typed, bin, extra_bin, field, call, aggregate, special, unsupported } {
    return switch (tag) {
        .atomic_load,
        .reduce,
        .reduce_optimized,
        .prefetch,
        .wasm_memory_grow,
        .atomic_rmw,
        .select,
        .mul_add,
        .legalize_vec_store_elem,
        .cmpxchg_weak,
        .cmpxchg_strong,
        .union_init,
        .shuffle_one,
        .shuffle_two,
        .assembly,
        => .special,
        .field_parent_ptr => .field,
        .cmp_vector, .cmp_vector_optimized => .extra_bin,
        .wasm_memory_size, .work_item_id, .work_group_size, .work_group_id => .none,
        .aggregate_init => .aggregate,
        .add,
        .add_optimized,
        .add_safe,
        .add_wrap,
        .add_sat,
        .sub,
        .sub_optimized,
        .sub_safe,
        .sub_wrap,
        .sub_sat,
        .mul,
        .mul_optimized,
        .mul_safe,
        .mul_wrap,
        .mul_sat,
        .div_float,
        .div_trunc,
        .div_floor,
        .div_ceil,
        .div_exact,
        .rem,
        .mod,
        .bit_and,
        .bit_or,
        .xor,
        .cmp_lt,
        .cmp_lte,
        .cmp_eq,
        .cmp_gte,
        .cmp_gt,
        .cmp_neq,
        .store,
        .store_safe,
        .array_elem_val,
        .slice_elem_val,
        .ptr_elem_val,
        .shl,
        .shl_exact,
        .shl_sat,
        .shr,
        .shr_exact,
        .set_union_tag,
        .min,
        .max,
        .div_float_optimized,
        .div_trunc_optimized,
        .div_floor_optimized,
        .div_ceil_optimized,
        .div_exact_optimized,
        .rem_optimized,
        .mod_optimized,
        .cmp_lt_optimized,
        .cmp_lte_optimized,
        .cmp_eq_optimized,
        .cmp_gte_optimized,
        .cmp_gt_optimized,
        .cmp_neq_optimized,
        .memcpy,
        .memmove,
        .memset,
        .memset_safe,
        .legalize_vec_elem_val,
        .atomic_store_unordered,
        .atomic_store_monotonic,
        .atomic_store_release,
        .atomic_store_seq_cst,
        => .bin,
        .is_null,
        .is_non_null,
        .is_null_ptr,
        .is_non_null_ptr,
        .is_err,
        .is_non_err,
        .is_err_ptr,
        .is_non_err_ptr,
        .ret,
        .ret_safe,
        .ret_load,
        .is_named_enum_value,
        .tag_name,
        .error_name,
        .sqrt,
        .sin,
        .cos,
        .tan,
        .exp,
        .exp2,
        .log,
        .log2,
        .log10,
        .floor,
        .ceil,
        .round,
        .trunc_float,
        .neg,
        .neg_optimized,
        .cmp_lte_errors_len,
        .set_err_return_trace,
        .c_va_end,
        => .un,
        .trap,
        .breakpoint,
        .dbg_empty_stmt,
        .unreach,
        .ret_addr,
        .frame_addr,
        .save_err_return_trace_index,
        .alloc,
        .ret_ptr,
        .err_return_trace,
        .c_va_start,
        .dbg_stmt,
        .runtime_nav_ptr,
        => .none,
        .not,
        .bit_cast,
        .bit_cast_safe,
        .ptr_cast,
        .ptr_from_int,
        .int_from_ptr,
        .error_cast,
        .error_from_int,
        .int_from_error,
        .union_from_enum,
        .load,
        .fptrunc,
        .fpext,
        .int_cast,
        .int_cast_safe,
        .trunc,
        .optional_payload,
        .optional_payload_ptr,
        .optional_payload_ptr_set,
        .errunion_payload_ptr_set,
        .wrap_optional,
        .unwrap_errunion_payload,
        .unwrap_errunion_err,
        .unwrap_errunion_payload_ptr,
        .unwrap_errunion_err_ptr,
        .wrap_errunion_payload,
        .wrap_errunion_err,
        .slice_ptr,
        .slice_len,
        .ptr_slice_len_ptr,
        .ptr_slice_ptr_ptr,
        .struct_field_ptr_index_0,
        .struct_field_ptr_index_1,
        .struct_field_ptr_index_2,
        .struct_field_ptr_index_3,
        .array_to_slice,
        .array_to_vector,
        .float_from_int,
        .splat,
        .int_from_float,
        .int_from_float_optimized,
        .int_from_float_safe,
        .int_from_float_optimized_safe,
        .get_union_tag,
        .clz,
        .ctz,
        .popcount,
        .byte_swap,
        .bit_reverse,
        .abs,
        .error_set_has_value,
        .addrspace_cast,
        .c_va_arg,
        .c_va_copy,
        => .typed,
        .slice,
        .slice_elem_ptr,
        .ptr_elem_ptr,
        .ptr_add,
        .ptr_sub,
        .add_with_overflow,
        .sub_with_overflow,
        .mul_with_overflow,
        .shl_with_overflow,
        => .extra_bin,
        .call, .call_always_tail, .call_never_tail, .call_never_inline => .call,
        .struct_field_ptr, .agg_field_val, .spirv_runtime_array_len => .field,
        else => .unsupported,
    };
}

/// Follow only runtime calls. Taking a comptime reference to an entry to size
/// its frame does not make the function doing the sizing suspend.
pub fn checkCallingConventions(zcu: *Zcu, errors: *std.zig.ErrorBundle.Wip) !void {
    const Pool = @import("../InternPool.zig");
    const gpa = zcu.gpa;
    var arena_state = std.heap.ArenaAllocator.init(gpa);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    const Edge = struct { caller: Pool.Index, next: ?usize, src: Zcu.LazySrcLoc };
    var edges: std.ArrayList(Edge) = .empty;
    var first: std.AutoHashMapUnmanaged(Pool.Index, usize) = .empty;
    for (zcu.reference_table.keys(), zcu.reference_table.values()) |unit, head| {
        const caller = switch (unit.unwrap()) {
            .func => |f| f,
            else => continue,
        };
        var index = head;
        while (index != std.math.maxInt(u32)) {
            const edge = zcu.all_references.items[index];
            index = edge.next;
            if (!edge.runtime_call) continue;
            const callee = edge.referenced.unwrap().func;
            const link = try first.getOrPut(arena, callee);
            const next: ?usize = if (link.found_existing) link.value_ptr.* else null;
            link.value_ptr.* = edges.items.len;
            try edges.append(arena, .{ .caller = caller, .next = next, .src = edge.src });
        }
    }
    var queue: std.ArrayList(Pool.Index) = .empty;
    var seen: std.AutoHashMapUnmanaged(Pool.Index, void) = .empty;
    var roots = zcu.coroutine_suspend_sites.keyIterator();
    while (roots.next()) |root| try queue.append(arena, root.*);
    while (queue.pop()) |f| {
        if ((try seen.getOrPut(arena, f)).found_existing) continue;
        var link = first.get(f);
        while (link) |idx| {
            const edge = edges.items[idx];
            link = edge.next;
            const info = zcu.typeToFunc(.fromInterned(zcu.funcInfo(edge.caller).ty)).?;
            if (info.cc == .auto) {
                try queue.append(arena, edge.caller);
            } else {
                const unit = Pool.AnalUnit.wrap(.{ .func = edge.caller });
                if (zcu.comp.config.incremental and !(try zcu.resolveReferences()).contains(unit)) continue;
                try @import("../Compilation.zig").addModuleErrorMsg(zcu, errors, .{
                    .src_loc = edge.src,
                    .msg = "call can suspend in a function with a non-auto calling convention",
                    .reference_trace_root = unit.toOptional(),
                }, false);
            }
        }
    }
}
