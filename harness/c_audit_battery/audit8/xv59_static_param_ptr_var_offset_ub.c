/* EXPECT UB | C17 6.7.6.3p7: p == b + 1 gives access to 2 elements, [static 3] needs 3 */
int f(int n, int a[static n]) { return a[0]; }
int main(void) { int b[3] = {1, 2, 3}; int *p = b + 1; return f(3, p); }
