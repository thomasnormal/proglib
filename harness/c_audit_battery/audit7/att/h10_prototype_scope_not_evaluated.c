/* EXPECT 1. A size expression at function prototype scope is treated as * and not evaluated (6.7.6.2p5). */
int main(void) { int n = 1; void (*fp)(int (*)[n++]) = 0; (void)fp; return n; }
