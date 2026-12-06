test {
    const e: error{A}!u32 = error.A;
    if (e) |*ptr| {} else |err| switch (err) {
        error.A => {},
    }
}

// run
// is_test=true
