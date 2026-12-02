/* EXPECT 31. */
int main(void) { int m = 3; int a[2][m]; a[1][2] = 7; return a[1][2] + (int)sizeof a; }
