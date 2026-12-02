/* s += 1 gives -32768 (implementation-defined conversion), bound <= 0: undefined (6.7.6.2p5). */
int main(void) { short s = 32767; int a[s += 1]; (void)a; return s < 0; }
