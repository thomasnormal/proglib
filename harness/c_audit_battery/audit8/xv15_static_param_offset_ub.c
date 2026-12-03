/* EXPECT UB | C17 6.7.6.3p7: the argument must give access to at least n elements; b + 1 gives 2 */
int f(int n, int a[static n]) { return a[0]; }
int main(void) { int b[3] = {1, 2, 3}; return f(3, b + 1); }
