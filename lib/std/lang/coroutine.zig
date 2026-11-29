const std = @import("../std.zig");
const Frame = std.lang.AsyncFrame;
const Entry = *const fn (*anyopaque) void;
// The compiler materializes a forwarding header only for a nested invocation
// whose identity is observed by @asyncFrame. Both headers occupy two words.
const Step = *const fn ([*]u8, *usize, usize, *anyopaque) callconv(.c) ?*anyopaque;
const Header = extern struct {
    pc: usize,
    target: extern union { step: Step, root: *Header },
};
comptime {
    std.debug.assert(@offsetOf(Header, "target") == @sizeOf(usize));
    std.debug.assert(@sizeOf(Header) == 2 * @sizeOf(usize));
}
const finished = std.math.maxInt(usize);

fn Coroutine(comptime func: anytype) type {
    const entry = if (@typeInfo(@TypeOf(func)) == .pointer) func.* else func;
    return struct {
        fn step(storage: [*]u8, pc_ptr: *usize, pc: usize, input: *anyopaque) callconv(.c) ?*anyopaque {
            _ = storage;
            _ = pc_ptr;
            _ = pc;
            const T = @TypeOf(entry);
            const F = if (@typeInfo(T) == .pointer) @typeInfo(T).pointer.child else T;
            if (@typeInfo(F) != .@"fn") @compileError("expected a function or comptime-known function pointer");
            if (F == @typeInfo(Entry).pointer.child) {
                @call(.always_inline, entry, .{input});
            } else {
                const args: *const std.meta.ArgsTuple(F) = @ptrCast(@alignCast(input));
                if (@typeInfo(@typeInfo(F).@"fn".return_type.?) == .error_union) {
                    _ = @call(.always_inline, entry, args.*) catch {};
                } else {
                    _ = @call(.always_inline, entry, args.*);
                }
            }
            return null;
        }
    };
}

pub inline fn current() ?*Frame {
    return @frame();
}

const frame_overhead = @sizeOf(Header) + @alignOf(Header) - 1;

pub inline fn size(comptime func: anytype) usize {
    return frame_overhead + @sizeOf(@Frame(Coroutine(func).step));
}

pub fn init(buffer: []u8, comptime func: Entry) *Frame {
    std.debug.assert(buffer.len == size(func));
    const header: *Header = @ptrFromInt(std.mem.alignForward(usize, @intFromPtr(buffer.ptr), @alignOf(Header)));
    header.* = .{ .target = .{ .step = Coroutine(func).step }, .pc = 0 };
    return @ptrCast(header);
}

pub fn advance(frame: *Frame, input: *anyopaque) ?*anyopaque {
    const handle: *Header = @ptrCast(@alignCast(frame));
    const header = if (handle.pc == finished - 1) handle.target.root else handle;
    const pc = header.pc;
    std.debug.assert(pc != finished);
    header.pc = finished;
    const bytes: [*]u8 = @ptrCast(header);
    return header.target.step(bytes, &header.pc, pc, input);
}
