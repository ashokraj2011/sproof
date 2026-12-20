package pilot;

import org.cprover.CProver;

public final class GroupHarness {
    public static void main(String[] args) {
        int len = CProver.nondetInt();
        CProver.assume(len >= 0 && len <= 8);

        boolean[] p = new boolean[len];
        boolean[] q = new boolean[len];
        boolean expected = false;

        for (int i = 0; i < len; i++) {
            boolean pi = CProver.nondetBoolean();
            boolean qi = CProver.nondetBoolean();
            p[i] = pi;
            q[i] = qi;
            expected = expected | (pi & qi);
        }

        boolean actual = GroupEvaluator.groupMatch(p, q);
        assert actual == expected;
    }
}
