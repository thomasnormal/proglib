int f(int n) { int v[n]; v[0] = 0; return (int)(sizeof v / sizeof v[0]); }
int main(void) { return f(5); }
