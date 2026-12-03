/* EXPECT 7 | C17 6.7.6.2p4: [*] in the prototype, the definition's bound is n */
int f(int n, int a[*]);
int f(int n, int a[n]) { return a[n - 1]; }
int main(void) { int b[3] = {1, 2, 7}; return f(3, b); }
