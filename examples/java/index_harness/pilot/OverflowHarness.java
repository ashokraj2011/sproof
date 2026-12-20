package pilot;

import org.cprover.CProver;

/** Demonstrates mathematical law (a > b) <=> (a - b > 0) failing under Java 32-bit overflow (SP-08). */
public final class OverflowHarness {
    public static void main(String[] args) {
        int a = CProver.nondetInt();
        int b = CProver.nondetInt();
        boolean expected = a > b;
        boolean actual = BoundedIndex.faultyGreaterThan(a, b);
        assert actual == expected;
    }
}
