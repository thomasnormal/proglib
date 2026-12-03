/* EXPECT 12 | C17 6.9.1p10, C23 6.7.2.5: q has the parameter's type int (*)[3] */
int f(int n, int (*p)[n]) { n = 9; __typeof__(p) q = p; return (int)sizeof *q; }
int main(void) { int b[2][3]; return f(3, b); }
