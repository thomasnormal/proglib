/* EXPECT 24 | C17 6.9.1p10, 6.7.6.2p5: the parameter type is fixed on entry */
int f(int n, int (*a)[n]) { n = 1; return (int)sizeof *a + (int)((char *)(a + 1) - (char *)a); }
int main(void) { int b[2][3] = {{0}}; return f(3, b); }
