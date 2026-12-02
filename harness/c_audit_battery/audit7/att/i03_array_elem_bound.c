/* EXPECT 20. */
int main(void) { int d[2] = {2, 5}; int a[d[1]]; a[0] = 0; return (int)sizeof a; }
