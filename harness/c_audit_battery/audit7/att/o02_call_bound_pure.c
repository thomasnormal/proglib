/* EXPECT 12. */
static int three(void) { return 3; }
int main(void) { int a[three()]; a[0] = 0; return (int)sizeof a; }
