fn f(a: i32) void {
    const a = 0;
    _ = a;
}
export fn entry() void {
    f(1);
}

// error
//
// :1:6: error: unused function parameter
