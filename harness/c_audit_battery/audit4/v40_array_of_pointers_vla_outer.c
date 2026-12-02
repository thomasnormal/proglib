int f(int n, int *a[n++]) { (void)a; return n; }
int main(void) { int x = 0; int *b[4] = {&x, &x, &x, &x}; return f(3, b); }
