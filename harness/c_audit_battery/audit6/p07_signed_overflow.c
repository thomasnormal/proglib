/* k + 2 overflows int: undefined (6.5p5). */
int main(void) { int k = 0x7fffffff, n = 0; int (*p)[n = k + 2 - 0x7fffffff] = 0; (void)p; return n; }
