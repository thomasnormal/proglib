int f(int n, int (*a)[n]) { return (*a)[n - 1]; }
int main(void) { int b[1][3] = {{1, 2, 7}}; return f(3, b); }
