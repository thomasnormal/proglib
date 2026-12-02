/* Bound (*p)++ == 2, n becomes 3. Defined: 36. */
int main(void) { int n = 2; int *p = &n; int a[(*p)++]; a[1] = 6; return n * 10 + a[1]; }
