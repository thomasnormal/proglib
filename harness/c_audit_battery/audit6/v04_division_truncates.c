/* 6.5.5p6: integer division truncates toward zero: -7 / 2 == -3, so n = 2. Defined: 2. */
int main(void) { int m = -7, n = 0; int a[n = m / 2 + 5]; a[0] = 0; return n; }
