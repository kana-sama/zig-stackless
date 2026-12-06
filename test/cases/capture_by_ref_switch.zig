test {
    const U = union(enum) { a: u32 };
    switch (U{ .a = 1 }) {
        .a => |*ident| {},
    }
}

// run
// is_test=true
