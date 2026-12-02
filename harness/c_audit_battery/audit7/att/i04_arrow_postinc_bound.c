/* EXPECT 43. */
struct S { int n; };
int main(void) { struct S s = {3}, *p = &s; int a[p->n++]; a[0] = 0; return s.n * 10 + (int)(sizeof a / 4); }
