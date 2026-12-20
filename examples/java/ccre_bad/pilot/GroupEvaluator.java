package pilot;

public final class GroupEvaluator {
    private GroupEvaluator() {}

    /** Defective optimization: scans p and q independently instead of aligned pairs. */
    public static boolean groupMatch(boolean[] p, boolean[] q) {
        boolean anyP = false;
        for (int i = 0; i < p.length; i++) {
            if (p[i]) {
                anyP = true;
            }
        }
        boolean anyQ = false;
        for (int i = 0; i < q.length; i++) {
            if (q[i]) {
                anyQ = true;
            }
        }
        return anyP && anyQ;
    }
}
