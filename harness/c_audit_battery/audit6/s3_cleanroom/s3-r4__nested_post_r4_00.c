/* EXPECT 0 */ int f(int n) { int a[n++]; { int b[n++]; return ((int)sizeof a + (int)sizeof b == 4 * (2 * 2 + 1)) ? 0 : 1; } } int main(void) { return f(2); }
