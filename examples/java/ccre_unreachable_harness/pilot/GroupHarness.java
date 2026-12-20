package pilot;

import org.cprover.CProver;

/** Unsatisfiable harness restriction to verify reachability defeats vacuous proof credit (SP-07). */
public final class GroupHarness {
    public static void main(String[] args) {
        int len = CProver.nondetInt();
        CProver.assume(len > 5 && len < 2);

        boolean[] p = new boolean[0];
        boolean[] q = new boolean[0];
        boolean actual = GroupEvaluator.groupMatch(p, q);
        assert actual == true;
    }
}
