package pilot;

/** Unrelated pure primitive Java kernel: bounded index clamp & 32-bit comparison (SP-08). */
public final class BoundedIndex {
    private BoundedIndex() {}

    public static int clamp(int value, int lo, int hi) {
        if (value < lo) {
            return lo;
        }
        if (value > hi) {
            return hi;
        }
        return value;
    }

    /** Faulty Java int rewrite of a > b using a - b > 0 (fails on signed 32-bit overflow). */
    public static boolean faultyGreaterThan(int a, int b) {
        return (a - b) > 0;
    }
}
