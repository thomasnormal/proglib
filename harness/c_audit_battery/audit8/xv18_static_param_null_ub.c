/* EXPECT UB | C17 6.7.6.3p7: a null argument for [static n] */
int f(int n, int a[static n]) { (void)a; return n; }
int main(void) { return f(1, 0); }
