/* EXPECT 8 | C23 6.7.2.5, 6.7.6.2p5: q has p's type, pointee int[2] */
int main(void) { int n = 2; int a[2]; int (*p)[n] = &a; n = 5; __typeof__(p) q = p; return (int)sizeof *q; }
