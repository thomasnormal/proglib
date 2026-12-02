/* EXPECT 29. */
struct S { int x; char c; };
int main(void) { int n = 3; struct S a[n]; a[2].x = 5; a[2].c = 'a'; return a[2].x + (int)sizeof a; }
