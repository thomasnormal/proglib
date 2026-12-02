/* EXPECT 8. */
int main(void) { int n = 3; int a[(n != 0) + 1]; a[0] = 0; return (int)sizeof a; }
