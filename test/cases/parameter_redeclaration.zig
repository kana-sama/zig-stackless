fn f(a: i32, a: i32) void {
    _ = a;
}
export fn entry() void {
    f(1, 2);
}

// compile
