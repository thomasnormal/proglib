/* EXPECT 8. A long bound of 2 (high bits clear). */
int main(void) { long n = 2; int a[n]; a[0] = 0; return (int)sizeof a; }
