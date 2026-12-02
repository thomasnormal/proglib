/* EXPECT 2. Compound literal of pointer-to-VLA type: n++ evaluated. */
int main(void) { int n = 1; int (*p)[1] = 0; void *q = (int (*)[n++]){ p }; (void)q; return n; }
