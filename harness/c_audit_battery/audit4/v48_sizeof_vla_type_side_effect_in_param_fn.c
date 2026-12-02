int f(int n, int (*a)[n]) { (void)a; return (int)sizeof(int[n++]) + n; }
int main(void) { int b[2][3] = {{0}}; return f(3, b); }
