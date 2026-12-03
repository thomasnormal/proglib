/* EXPECT UB | C17 6.8p4, 6.5p2: the typedef's two size expressions write n unsequenced; n ends 5 or 6 */
int main(void) { int n = 2; typedef int T[n *= 2][n += 1]; return n; }
