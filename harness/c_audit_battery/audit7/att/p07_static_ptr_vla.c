/* EXPECT 3. A block-scope static pointer to a VLA (allowed, 6.7.6.2p2); its size expression is evaluated each time the declaration is reached. */
int f(int *n) { static int (*p)[(*n)++]; (void)p; return 0; }
int main(void) { int n = 1; f(&n); f(&n); return n; }
