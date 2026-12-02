/* EXPECT 112. typeof(a[i++]) with a VM type: the operand is evaluated (C23 6.7.3.6p?); i becomes 1. */
int main(void) { int n = 3, i = 0; int a[2][n]; a[0][0] = 0; typeof(a[i++]) b; b[0] = 0; return i * 100 + (int)sizeof b; }
