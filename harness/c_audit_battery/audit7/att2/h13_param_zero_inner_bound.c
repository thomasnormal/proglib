/* EXPECT UB. The inner size expression of a VM parameter evaluates to 0 on entry (6.7.6.2p5). */
int f(int m, int (*a)[m]) { (void)a; return 7; }
int main(void) { int b[1][1] = {{0}}; return f(0, (void *)b); }
