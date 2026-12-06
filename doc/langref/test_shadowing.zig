const pi = 3.14;

test "inside test block" {
    // Let's even go inside another block
    {
        const pi = .{pi};
        try @import("std").testing.expect(pi[0] == 3.14);
    }
}

// test
