/* p04 with separate declarations: -7 / 2 == -3, n = 2. Defined: 2. */
int main(void) { int m = -7; int n = 0; int (*p)[n = m / 2 + 5] = 0; (void)p; return n; }
