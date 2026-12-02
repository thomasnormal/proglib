/* EXPECT 1. Relational operator on long operands in a bound (result type int). */
int main(void) { long x = 5000000000L, y = 1; int a[(x > y) + 1]; a[0] = 0; return (int)(sizeof a / sizeof a[0]) == 2; }
