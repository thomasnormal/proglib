/* EXPECT 27. n <= (m += 1): m becomes 2, n stays 2, bound 5. */
int main(void) { int n = 2, m = 1; int a[n <= (m += 1) ? 5 : 7]; a[0] = 0; return n * 10 + m + (int)(sizeof a / 4); }
