#include <assert.h>

int clamp(int value, int lo, int hi);
int nondet_int(void);
void __CPROVER_assume(_Bool);

void clamp_harness(void) {
    int v = nondet_int();
    int lo = nondet_int();
    int hi = nondet_int();
    __CPROVER_assume(lo <= hi);

    int res = clamp(v, lo, hi);
    assert(res >= lo && res <= hi);
}
