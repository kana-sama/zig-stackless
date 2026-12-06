test {
    if (@as(error{A}!u32, 1)) |*ident| {} else |err| {}
}

// run
// is_test=true
