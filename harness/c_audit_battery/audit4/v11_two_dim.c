int f(int n, int m) { int v[n][m]; v[0][0] = 0; return (int)sizeof v; }
int main(void) { return f(2, 3); }
