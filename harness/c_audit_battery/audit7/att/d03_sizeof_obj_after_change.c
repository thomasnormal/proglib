/* EXPECT 12. The size of a is fixed at its declaration. */
int main(void) { int n = 3; int a[n]; a[0] = 0; n = 7; return (int)sizeof a; }
