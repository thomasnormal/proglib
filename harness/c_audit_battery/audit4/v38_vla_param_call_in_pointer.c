int g;
int bump(void) { return ++g; }
int f(int (*a)[bump()]) { (void)a; return g; }
int main(void) { int b[2][1] = {{0}}; return f(b) * 10 + g; }
