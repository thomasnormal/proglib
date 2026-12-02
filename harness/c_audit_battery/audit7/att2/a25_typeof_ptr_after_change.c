/* EXPECT 12. typeof(*p) is int[3], fixed when p was declared. */
int main(void) { int n = 3; int b[3] = {0}; int (*p)[n] = &b; n = 9; typeof(*p) c; c[0] = 0; return (int)sizeof c; }
