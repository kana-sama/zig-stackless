export fn destructure() void {
    const a, const a = .{ 1, 2 };
    _ = a;
}

// error
//
// :2:11: error: unused local constant
