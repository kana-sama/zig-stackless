export fn entry() void {
    _ = @asyncSuspend(42);
}

// error
//
// :2:23: error: expected type '*anyopaque', found 'comptime_int'
