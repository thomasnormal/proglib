int f(int n, int (*a)[n++]) { (void)a; return n; }
int main(void) { int b[2][4] = {{0}}; return f(3, b); }
