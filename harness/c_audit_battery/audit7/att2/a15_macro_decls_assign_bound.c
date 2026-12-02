/* EXPECT 15. m, n declared by one macro, bound (n = m + 1) by another: n becomes 6, m stays 5. */
#define DECL int m = 5, n = 0;
#define B (n = m + 1)
int main(void) { DECL int (*p)[B] = 0; (void)p; return n * 10 + m - 50 + 0 * m + (m - 5) * 100 + n - 6; }
