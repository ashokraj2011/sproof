package pilot;

/** Ordinary JVM regression replay demonstrating the counterexample against real compiled bytecode (SP-07). */
public final class GroupReplayTest {
    public static void main(String[] args) {
        boolean[] p = new boolean[] { false, true };
        boolean[] q = new boolean[] { true, false };
        boolean result = GroupEvaluator.groupMatch(p, q);
        System.out.println("groupMatch([false,true],[true,false])=" + result);
        if (result) {
            System.exit(1);
        }
    }
}
