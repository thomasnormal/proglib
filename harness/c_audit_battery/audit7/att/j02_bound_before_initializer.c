/* EXPECT 2. The end of a full declarator is a sequence point (6.7.6p3): the initializer sees n == 2. */
int main(void) { int n = 1; int (*p)[n++] = 0; int k = n; (void)p; return k; }
