package pilot;

public final class GroupEvaluator {
    private GroupEvaluator() {}

    public static boolean groupMatch(boolean[] p, boolean[] q) {
        for (int i = 0; i < p.length; i++) {
            if (p[i] && q[i]) {
                return true;
            }
        }
        return false;
    }
}
