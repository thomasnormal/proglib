/* EXPECT 4. The parameter's type int (*)[m] is fixed on entry (C17 6.9.1p10); changing m later does not change the stride. */
int f(int n, int m, int a[n][m]) { m = 1; return a[1][0]; }
int main(void) { int b[2][3] = {{1, 2, 3}, {4, 5, 6}}; return f(2, 3, b); }
