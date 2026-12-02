/* pointer-to-VLA form of v04: -7 / 2 == -3 (6.5.5p6), n = 2. Defined: 2. */
int main(void) { int m = -7, n = 0; int (*p)[n = m / 2 + 5] = 0; (void)p; return n; }
