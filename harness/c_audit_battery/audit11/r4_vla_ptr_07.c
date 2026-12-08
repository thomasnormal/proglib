/* EXPECT 0 */
int f(int n) { int a[n+8]; int (*p)[n+8] = &a; return ((int)sizeof *p == (n+8)*4 && (int)sizeof **p == 4) ? 0 : 1; } int main(void) { return f(2); }
