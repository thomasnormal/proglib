/* EXPECT UB. Bound -1 (6.7.6.2p5). */
int main(void) { int n = -1; int a[n]; (void)a; return 1; }
