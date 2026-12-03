/* EXPECT 9 | C17 6.7.6.3p7: the argument provides 2 elements */
int f(int a[static 2]) { return a[0] + a[1]; }
int main(void) { int b[2] = {4, 5}; return f(b); }
