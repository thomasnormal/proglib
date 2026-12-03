/* EXPECT UNSPEC | C17 6.9.1p10, 6.8p4: b's bound reads n before or after a's n++: 12 or 16 */
int f(int n, int (*a)[n++], int (*b)[n]) { (void)a; return (int)sizeof *b; }
int main(void) { return f(3, 0, 0); }
