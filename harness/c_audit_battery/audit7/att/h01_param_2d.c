/* EXPECT 4. */
int f(int n, int a[n][n]) { return a[1][1]; }
int main(void) { int b[2][2] = {{1, 2}, {3, 4}}; return f(2, b); }
