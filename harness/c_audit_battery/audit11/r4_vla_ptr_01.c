/* EXPECT 0 */
int f(int n) { int a[n+2]; int (*p)[n+2] = &a; return ((int)sizeof *p == (n+2)*4 && (int)sizeof **p == 4) ? 0 : 1; } int main(void) { return f(2); }
