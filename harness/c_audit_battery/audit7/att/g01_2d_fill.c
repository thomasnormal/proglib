/* EXPECT 12. */
int main(void) { int n = 2, m = 3; int a[n][m]; for (int i = 0; i < n; i++) for (int j = 0; j < m; j++) a[i][j] = i * 10 + j; return a[1][2]; }
