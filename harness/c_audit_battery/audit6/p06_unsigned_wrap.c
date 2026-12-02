/* unsigned wrap: (0u - 1u) / 0x10000000u + 1u == 16. Defined: 16. */
int main(void) { unsigned u = 0, n = 0; int (*p)[n = (u - 1u) / 0x10000000u + 1u] = 0; (void)p; return (int)n; }
