export fn forCaptures() void {
    for (0..1, 0..) |x, x| {
        _ = x;
    }
}

export fn switchCaptures() void {
    const U = union(enum) { a: u8, b: u8 };
    switch (U{ .a = 1 }) {
        inline else => |x, x| {
            _ = x;
        },
    }
}

// error
//
// :2:22: error: unused capture
// :10:25: error: unused capture
