/* EXPECT 6. */
int f(int n, int (*a)[n]) { return a[1][2]; }
int main(void) { int b[2][3] = {{1, 2, 3}, {4, 5, 6}}; return f(3, b); }
