/* EXPECT 33. n++ (outer, adjusted away) and m++ (inner). Lane rows show the compilers evaluate both. */
int f(int n, int m, int a[n++][m++]) { (void)a; return n * 10 + m - 30 + 30; }
int main(void) { int b[2][2] = {{0}}; return f(2, 2, b); }
