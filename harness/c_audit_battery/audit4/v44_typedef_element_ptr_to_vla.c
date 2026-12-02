typedef int T2[2];
int f(int n, T2 (*a)[n++]) { (void)a; return n; }
int main(void) { T2 b[4][4]; return f(3, b); }
