/* EXPECT 43. Bound n++ evaluated once at the declaration (C17 6.8p3, 6.7.6.2p5). */
int main(void) { int n = 3; int a[n++]; a[0] = 0; return n * 10 + (int)(sizeof a / sizeof a[0]); }
