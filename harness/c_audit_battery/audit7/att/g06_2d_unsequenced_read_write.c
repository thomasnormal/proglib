/* EXPECT UB. Size expressions n and n++ unsequenced (C17 6.8p4, 6.5p2). */
int main(void) { int n = 2; int a[n][n++]; a[0][0] = 0; return n; }
