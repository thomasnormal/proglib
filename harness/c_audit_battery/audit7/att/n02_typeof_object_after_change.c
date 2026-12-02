/* EXPECT 12. typeof(a) has a's VLA type (size fixed at a's declaration). */
int main(void) { int n = 3; int a[n]; a[0] = 0; n = 9; typeof(a) b; b[0] = 0; return (int)sizeof b; }
