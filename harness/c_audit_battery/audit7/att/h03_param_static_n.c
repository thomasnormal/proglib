/* EXPECT 3. */
int f(int n, int a[static n]) { return a[n - 1]; }
int main(void) { int b[3] = {1, 2, 3}; return f(3, b); }
