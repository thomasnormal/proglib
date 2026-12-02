/* EXPECT 26. sizeof a / sizeof a[0] == 2, sizeof a == 24. */
int main(void) { int n = 2, m = 3; int a[n][m]; a[0][0] = 0; return (int)(sizeof a / sizeof a[0]) + (int)sizeof a; }
