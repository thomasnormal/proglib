/* EXPECT UB. int a[2][m] with m == 0 on entry. */
int f(int m, int a[2][m]) { (void)a; return 7; }
int main(void) { int b[2][1] = {{0}}; return f(0, (void *)b); }
