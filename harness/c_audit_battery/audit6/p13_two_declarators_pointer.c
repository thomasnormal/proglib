/* each full declarator evaluates its bound in order. Defined: 4. */
int main(void) { int n = 2; int (*p)[n++] = 0, (*q)[n++] = 0; (void)p; (void)q; return n; }
