/* EXPECT 22 | C17 6.7.6.2p5: *p's extent is fixed at its declarator; the inner n is another object */
int main(void) { int n = 3; int a[3]; int (*p)[n] = &a; { int n = 10; return (int)sizeof *p + n; } }
