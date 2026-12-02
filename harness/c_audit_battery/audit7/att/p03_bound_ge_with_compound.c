/* EXPECT 33. n >= 2 ? (n += 1) : 1: n becomes 3, bound 3. */
int main(void) { int n = 2; int a[n >= 2 ? (n += 1) : 1]; a[0] = 0; return n * 10 + (int)(sizeof a / 4); }
