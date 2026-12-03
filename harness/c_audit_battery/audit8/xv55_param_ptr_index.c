/* EXPECT 5 | C17 6.9.1p10, 6.5.2.1 */
int f(int n, int (*a)[n]) { return a[1][2]; }
int main(void) { int b[2][3] = {{0, 1, 2}, {3, 4, 5}}; return f(3, b); }
