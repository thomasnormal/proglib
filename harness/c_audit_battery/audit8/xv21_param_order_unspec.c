/* EXPECT UNSPEC | C17 6.9.1p10 gives no order between two parameters' size expressions (6.8p4): 7 or 8 */
int f(int n, int a[n *= 2], int b[n += 1]) { (void)a; (void)b; return n; }
int main(void) { int x[16] = {0}; return f(3, x, x); }
