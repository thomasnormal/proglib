/* EXPECT 36. sizeof a[0] of int a[n][m] after m changes: 12; sizeof a: 24. */
int main(void) { int n = 2, m = 3; int a[n][m]; a[0][0] = 0; m = 7; return (int)(sizeof a[0] + sizeof a); }
