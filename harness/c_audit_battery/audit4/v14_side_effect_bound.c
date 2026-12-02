int f(int n) { int v[n++]; v[0] = 0; return n; }
int main(void) { return f(2); }
