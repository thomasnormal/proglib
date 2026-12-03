/* EXPECT 12 | C17 6.5.2.3, 6.7.6.2p5: the bound is a member read */
struct P { int n; };
int main(void) { struct P s = { 3 }; int a[s.n]; return (int)sizeof a; }
