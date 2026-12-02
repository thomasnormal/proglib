int g(int m, int b[m]) { (void)b; return m; }
int f(int n, int (*fp)(int m, int b[m++])) { (void)fp; return n; }
int main(void) { return f(3, g); }
