/* EXPECT 7 | C17 6.2.1: two declarations from one macro expansion; the bound is m */
#define DECL2(x, y) int x = 2; int y = 7;
int main(void) { DECL2(n, m) int a[m]; a[0] = n; return (int)(sizeof a / sizeof a[0]); }
