int f(int n, int a[n++]) { (void)a; return n; }
int main(void) { int b[4] = {0}; return f(3, b); }
