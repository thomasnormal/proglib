/* EXPECT 31. */
int main(void) { int n = 2; int a[n][3]; a[1][2] = 7; return a[1][2] + (int)sizeof a; }
