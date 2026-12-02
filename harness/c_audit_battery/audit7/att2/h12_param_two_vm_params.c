/* EXPECT 5. Two VM parameters, each with n++: both size expressions are evaluated on entry. */
int f(int n, int (*a)[n++], int (*b)[n++]) { (void)a; (void)b; return n; }
int main(void) { int x[1][3] = {{0}}, y[1][4] = {{0}}; return f(3, x, y); }
