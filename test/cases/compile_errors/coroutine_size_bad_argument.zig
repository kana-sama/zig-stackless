export fn entry() usize {
    return @asyncFrameSize(42);
}

// error
//
// :2:28: error: expected a function or comptime-known function pointer, found 'comptime_int'
