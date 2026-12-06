/* EXPECT 0 */ int f(int n) { int a[n++]; { int b[n++]; return ((int)sizeof a + (int)sizeof b == 36) ? 0 : 1; } } int main(void) { return f(4); }
