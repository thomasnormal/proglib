/* same, n declared alone. Defined: 10. */
int main(void) { int m = 9; int n = 0; int (*p)[n = m + 1] = 0; (void)p; return n; }
