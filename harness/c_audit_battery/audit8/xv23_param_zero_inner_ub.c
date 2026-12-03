/* EXPECT UB | C17 6.7.6.2p5: the evaluated size expression is 0 */
int f(int n, int (*a)[n]) { (void)a; return 7; }
int main(void) { return f(0, 0); }
