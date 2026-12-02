/* EXPECT 1. The conditional operands are arrays that decay to int *, so the operand is not of VLA type and is not evaluated: k stays 1, s == 8. */
int main(void) { int n = 3, k = 1; int a[n]; a[0] = 0; int s = (int)sizeof (k++ ? a : a); return k + s / 100; }
