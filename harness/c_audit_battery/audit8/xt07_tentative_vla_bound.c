/* EXPECT 40 | C17 6.9.2p2, 6.7.6.2p5: the bound reads the one object */
int n;
int f(void) { int a[n + 1]; return (int)(sizeof a / sizeof a[0]); }
int n = 3;
int main(void) { return f() * 10; }
