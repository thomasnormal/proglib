int f(int n) { int v[n + 1]; v[0] = 1; return (int)(sizeof v / sizeof v[0]); }
int main(void) { return f(2); }
