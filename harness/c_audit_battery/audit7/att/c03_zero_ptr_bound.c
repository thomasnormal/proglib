/* EXPECT UB. Bound 0 in a pointer-to-VLA declarator is evaluated and must be > 0 (6.7.6.2p5). */
int main(void) { int n = 0; int (*p)[n] = 0; (void)p; return 1; }
