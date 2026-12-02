/* EXPECT UB. The bound reads an uninitialized automatic object whose address is never taken (6.3.2.1p2). */
int main(void) { int n; int (*p)[n] = 0; (void)p; return 1; }
