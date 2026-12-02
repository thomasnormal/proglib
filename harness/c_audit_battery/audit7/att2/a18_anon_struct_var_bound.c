/* EXPECT 12. The variable s begins at the same offset as its anonymous struct definition. */
int main(void) { struct { int n; } s = {3}; int a[s.n]; a[0] = 0; return (int)sizeof a; }
