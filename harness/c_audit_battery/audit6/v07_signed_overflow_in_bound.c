/* k + 2 overflows int: undefined (6.5p5). UBSan reports signed-integer-overflow. */
int main(void) { int k = 0x7fffffff, n = 0; int a[n = k + 2 - 0x7fffffff]; a[0] = 0; return n; }
