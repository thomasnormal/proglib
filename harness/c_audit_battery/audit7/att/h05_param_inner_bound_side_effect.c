/* EXPECT 4. Size expressions of variably modified parameters are evaluated on entry (C17 6.9.1p10): m++ runs. */
int f(int m, int a[2][m++]) { (void)a; return m; }
int main(void) { int b[2][3] = {{0}}; return f(3, b); }
