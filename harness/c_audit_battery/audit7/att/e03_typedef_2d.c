/* EXPECT 24. Both bounds fixed at the typedef. */
int main(void) { int n = 2, m = 3; typedef int T[n][m]; n = 9; m = 9; T a; a[1][2] = 7; return (int)sizeof a; }
