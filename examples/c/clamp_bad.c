/* Defective clamp: forgets upper bound check. */
int clamp(int value, int lo, int hi) {
    if (value < lo) return lo;
    return value;
}
