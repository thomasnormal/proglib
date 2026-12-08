/* EXPECT 0 */
int f(int n) { int a[n+3]; int (*p)[n+3] = &a; return ((int)sizeof *p == (n+3)*4 && (int)sizeof **p == 4) ? 0 : 1; } int main(void) { return f(2); }
