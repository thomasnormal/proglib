int g(int (*p)[4]) { (void)p; return 0; }
int f(int n, int (*fp)(int (*)[n++])) { (void)fp; return n; }
int main(void) { return f(3, (int (*)(int (*)[]))g); }
