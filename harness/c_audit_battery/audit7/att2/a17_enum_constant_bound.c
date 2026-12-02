/* EXPECT 16. */
enum { K = 3 };
int main(void) { int n = 1; int a[n + K]; a[0] = 0; return (int)sizeof a; }
