int f(int n, int (*a)[n][n++]) { (void)a; return n; }
int main(void) { int b[3][3][4] = {{{0}}}; return f(3, b); }
