/* EXPECT 12. Equality operator in a bound. */
int main(void) { int n = 2; int a[n == 2 ? 3 : 4]; a[0] = 0; return (int)sizeof a; }
