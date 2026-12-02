/* p07 with separate declarations: k + 2 overflows, undefined. */
int main(void) { int k = 0x7fffffff; int n = 0; int (*p)[n = k + 2 - 0x7fffffff] = 0; (void)p; return n; }
