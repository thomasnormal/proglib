/* EXPECT UB | C17 6.8p4, 6.5p2: one parameter type, two unsequenced writes of n; n ends 5 or 6 */
int f(int n, int (*a)[n *= 2][n += 1]) { (void)a; return n; }
int main(void) { return f(2, 0); }
