/* EXPECT UB. Argument int (*)[3] for parameter int (*)[n] with n == 2: incompatible at run time (6.7.6.2p6, 6.5.2.2p6/p2). */
int f(int n, int (*a)[n]) { return a[1][0]; }
int main(void) { int b[2][3] = {{1, 2, 3}, {4, 5, 6}}; return f(2, b); }
