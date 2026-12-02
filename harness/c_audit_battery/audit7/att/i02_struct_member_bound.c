/* EXPECT 12. Bound read from a struct member. */
struct S { int n; };
int main(void) { struct S s = {3}; int a[s.n]; a[0] = 0; return (int)sizeof a; }
