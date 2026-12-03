/* EXPECT 45 | C17 6.7.6.2p5, 6.8p3: the size expression is evaluated once when the declaration is reached */
int main(void) { int n = 5; int a[n--]; a[0] = 0; return n * 10 + (int)(sizeof a / sizeof a[0]); }
