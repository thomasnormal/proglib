/* EXPECT 22. Two pointer-to-VLA declarators produced by one macro: both bounds evaluated. */
#define TWO int (*p)[n++] = 0, (*q)[m++] = 0;
int main(void) { int n = 1, m = 1; TWO (void)p; (void)q; return n * 10 + m; }
