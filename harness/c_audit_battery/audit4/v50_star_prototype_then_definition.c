int f(int, int a[*]);
int f(int n, int a[n]) { return a[n - 1] + n; }
int main(void) { int b[3] = {1, 2, 3}; return f(3, b); }
