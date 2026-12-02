/* EXPECT 13. Bound f() with a side effect on g, evaluated once (6.7.6.2p5). Lane's declared gap: call bounds refuse. */
int g;
int f(void) { g += 10; return 3; }
int main(void) { int a[f()]; a[0] = 0; return g + (int)(sizeof a / sizeof a[0]); }
