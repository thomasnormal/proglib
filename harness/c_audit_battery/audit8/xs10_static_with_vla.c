/* EXPECT 23 | C17 6.2.4p3 (static counter) and 6.7.6.2p5 (VLA per call) */
int f(int n) { static int calls = 0; int a[n]; a[0] = 0; calls++; return calls * 10 + (int)(sizeof a / sizeof a[0]); }
int main(void) { f(2); return f(3); }
