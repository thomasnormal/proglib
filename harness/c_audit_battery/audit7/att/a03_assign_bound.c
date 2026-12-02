/* EXPECT 20. Bound n = 4 assigns n (6.5.16). */
int main(void) { int n = 0; int a[n = 4]; a[0] = 0; return n + (int)sizeof a; }
