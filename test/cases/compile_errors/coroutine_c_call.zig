fn child(arg: *anyopaque) void {
    _ = @asyncSuspend(arg);
}
export fn play(arg: *anyopaque) void {
    child(arg);
}

// error
//
// :5:10: error: call can suspend in a function with a non-auto calling convention
