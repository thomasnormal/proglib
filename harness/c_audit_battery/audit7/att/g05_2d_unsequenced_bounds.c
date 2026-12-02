/* EXPECT UB. The two size expressions are unsequenced with respect to one another (C17 6.8p4) and both modify n. */
int main(void) { int n = 1; int a[n++][n++]; a[0][0] = 0; return n; }
