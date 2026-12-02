/* unsigned arithmetic wraps: (0u - 1u) / 0x10000000u + 1u == 16. Defined: 16. */
int main(void) { unsigned u = 0, n = 0; int a[n = (u - 1u) / 0x10000000u + 1u]; a[0] = 0; return (int)n; }
