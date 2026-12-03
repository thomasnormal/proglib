/* EXPECT 8 | C23 6.7.2.5, 6.7.6.2p5: *p's type was fixed with n == 2 */
int main(void) { int n = 2; int a[2]; int (*p)[n] = &a; n = 7; __typeof__(*p) c; return (int)sizeof c; }
