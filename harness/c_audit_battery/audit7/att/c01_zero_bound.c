/* EXPECT UB. Bound 0 (6.7.6.2p5). */
int main(void) { int n = 0; int a[n]; (void)a; return 1; }
