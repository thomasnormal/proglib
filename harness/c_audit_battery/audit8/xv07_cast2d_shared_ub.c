/* EXPECT UB | C17 6.8p4, 6.5p2: the cast type's two size expressions write n unsequenced; n ends 5 or 6 */
int main(void) { int n = 2; int b[32] = {0}; void *q = (int (*)[n *= 2][n += 1])b; (void)q; return n; }
