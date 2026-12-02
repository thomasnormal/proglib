/* EXPECT 12. */
int main(void) { int n = 3; typedef int T[n]; n = 5; T a; a[0] = 0; return (int)sizeof a; }
