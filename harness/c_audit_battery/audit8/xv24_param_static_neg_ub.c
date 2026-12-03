/* EXPECT UB | C17 6.7.6.2p5, 6.7.6.3p7: negative size for [static n] */
int f(int n, int a[static n]) { (void)a; return 7; }
int main(void) { int b[1] = {0}; return f(-1, b); }
