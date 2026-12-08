/* EXPECT 0 */
int f(int n) { int a[n+4]; int (*p)[n+4] = &a; return ((int)sizeof *p == (n+4)*4 && (int)sizeof **p == 4) ? 0 : 1; } int main(void) { return f(2); }
