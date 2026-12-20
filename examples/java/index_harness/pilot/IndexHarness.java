package pilot;

import org.cprover.CProver;

public final class IndexHarness {
    public static void main(String[] args) {
        int value = CProver.nondetInt();
        int lo = CProver.nondetInt();
        int hi = CProver.nondetInt();
        CProver.assume(lo <= hi);

        int res = BoundedIndex.clamp(value, lo, hi);
        boolean expectedInBounds = (res >= lo && res <= hi);
        boolean expectedIdempotent = (value < lo ? res == lo : (value > hi ? res == hi : res == value));
        assert expectedInBounds && expectedIdempotent;
    }
}
