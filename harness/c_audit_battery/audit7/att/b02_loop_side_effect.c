/* EXPECT 63. */
int main(void) { int n = 0, s = 0; for (int i = 0; i < 3; i++) { int a[++n]; a[0] = 0; s += (int)(sizeof a / sizeof a[0]); } return s * 10 + n; }
