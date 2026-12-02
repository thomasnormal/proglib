/* EXPECT 12. C23 allows = {} for a VLA (6.7.10p4); it zero-initialises. */
int main(void) { int n = 3; int a[n] = {}; return a[0] + a[1] + a[2] + (int)sizeof a; }
