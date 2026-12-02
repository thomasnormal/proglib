/* EXPECT 24. Comma operator in a bound: n++ sequenced before n + 2 (6.5.17). */
int main(void) { int n = 1; int a[(n++, n + 2)]; a[0] = 0; return n * 10 + (int)(sizeof a / sizeof a[0]); }
