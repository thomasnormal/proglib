// CLASS: defined=4 (typeof of a VM type evaluates the operand, 6.7.3.6)
int main(void) { int n = 3; __typeof__(int[n++]) *p = 0; (void)p; return n; }
