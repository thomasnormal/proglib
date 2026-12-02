int f(int n, int (*a[2])[n++]) { (void)a; return n; }
int main(void) { int x[4] = {0}; int (*b[2])[4] = {&x, &x}; return f(3, b); }
