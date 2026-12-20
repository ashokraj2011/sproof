#include <assert.h>

int clamp(int value, int lo, int hi);
int nondet_int(void);
void __CPROVER_assume(_Bool);

void clamp_harness(void) {
    int x = nondet_int();
    __CPROVER_assume(x > 10 && x < 5);
    int res = clamp(x, 0, 10);
    assert(res == 999);
}
