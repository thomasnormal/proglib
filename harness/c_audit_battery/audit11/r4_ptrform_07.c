/* EXPECT 0 */
int f(int n) { int a[n+2]; int *p=a; return ((int)sizeof((int)*p) == 4) ? 0 : 1; } int main(void) { return f(2); }
