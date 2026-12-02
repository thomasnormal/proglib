int f(int n) { int v[n]; for (int i = 0; i < n; i++) v[i] = i * i; return v[n - 1]; }
int main(void) { return f(4); }
