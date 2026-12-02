/* C23 6.7.3.6p?: typeof of a variably modified type evaluates its operand: n becomes 4. Defined: 4. */
int main(void) { int n = 3; typeof_unqual(int[n++]) *p = 0; (void)p; return n; }
