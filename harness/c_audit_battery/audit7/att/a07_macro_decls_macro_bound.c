/* EXPECT 32. m and n declared by one macro expansion, bound written by another macro: m + n*10 = 32. */
#define DECL int m = 2, n = 3;
#define B (m + n * 10)
int main(void) { DECL int a[B]; a[0] = 0; return (int)(sizeof a / sizeof a[0]); }
