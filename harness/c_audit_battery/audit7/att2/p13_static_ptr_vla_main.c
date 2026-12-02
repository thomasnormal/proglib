/* EXPECT 2. A block-scope static pointer to a VLA: the size expression is evaluated when the declaration is reached. */
int main(void) { int n = 1; static int (*p)[n++]; (void)p; return n; }
