/* EXPECT 0 */
int f(int n) { int a[n+6]; int (*p)[n+6] = &a; return ((int)sizeof *p == (n+6)*4 && (int)sizeof **p == 4) ? 0 : 1; } int main(void) { return f(2); }
