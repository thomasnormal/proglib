int f(int n) { int (*p)[n++] = 0; (void)p; return n; }
int main(void) { return f(3); }
