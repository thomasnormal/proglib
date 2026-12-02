/* EXPECT 21. Row pointer into a 2D VLA. */
int main(void) { int n = 3, m = 4; int a[n][m]; for (int i = 0; i < n; i++) for (int j = 0; j < m; j++) a[i][j] = i * 10 + j; int (*r)[m] = a + 2; return (*r)[1]; }
