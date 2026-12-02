int f(int n) { void *v = 0; int (*p)[4] = (int (*)[n++])v; (void)p; return n; }
int main(void) { return f(3); }
