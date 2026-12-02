/* s += 1 gives -32768, bound <= 0: undefined (6.7.6.2p5). */
int main(void) { short s = 32767; int (*p)[s += 1] = 0; (void)p; return s < 0; }
