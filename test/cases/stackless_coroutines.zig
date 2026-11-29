const std = @import("std");
const Frame = std.lang.AsyncFrame;
const Context = struct {
    root: ?*Frame = null,
    leaf: ?*Frame = null,
    sum: u32 = 0,
    cleaned: u8 = 0,
    slow: bool,
};

fn synchronous() ?*Frame {
    return @asyncFrame();
}

fn wait(ctx: *Context, start: u32) error{Cancel}!u32 {
    var elapsed = start;
    defer ctx.cleaned += 1;
    ctx.leaf = @asyncFrame();
    std.debug.assert(ctx.leaf != null and synchronous() == null);
    while (elapsed < 4) {
        const input: *const u8 = @ptrCast(@asyncSuspend(ctx.leaf.?));
        if (input.* == 0) return error.Cancel;
        elapsed += input.*;
    }
    return elapsed;
}

fn game(raw: *anyopaque) void {
    const ctx: *Context = @ptrCast(@alignCast(raw));
    ctx.root = @asyncFrame();
    ctx.sum = switch (ctx.slow) {
        true => wait(ctx, 0) catch 100,
        false => wait(ctx, 2) catch 100,
    };
}

pub fn main() void {
    var a: Context = .{ .slow = true };
    var b: Context = .{ .slow = false };
    var buf1: [@asyncFrameSize(game)]u8 = undefined;
    var buf2: [@asyncFrameSize(&game)]u8 = undefined;
    const first = @asyncInit(&buf1, game);
    const second = @asyncInit(&buf2, &game);
    var increment: u8 = 2;
    const one = @asyncResume(first, &a).?;
    const two = @asyncResume(second, &b).?;
    std.debug.assert(a.root == first and b.root == second);
    std.debug.assert(one != two and a.leaf != a.root and b.leaf != b.root);
    std.debug.assert(@asyncResume(a.leaf.?, &increment) == one);
    std.debug.assert(@asyncResume(b.leaf.?, &increment) == null);
    std.debug.assert(b.sum == 4 and b.cleaned == 1 and a.cleaned == 0);
    increment = 0;
    std.debug.assert(@asyncResume(first, &increment) == null);
    std.debug.assert(a.sum == 100 and a.cleaned == 1);
    std.debug.assert(synchronous() == null);
    comptime std.debug.assert(@asyncFrameSize(wait) >= @sizeOf(usize));
}

// run
// backend=selfhosted,llvm
// target=aarch64-macos
