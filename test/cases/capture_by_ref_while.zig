test {
    while (@as(error{A}!u32, error.A)) |*foo| {} else |err| {}
}

// run
// is_test=true
