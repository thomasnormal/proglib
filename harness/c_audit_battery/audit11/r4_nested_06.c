/* EXPECT 0 */
int f(int n) { int a[n++]; { int n = 8; int b[n++]; if ((int)sizeof b != 8*4) return 1; } return ((int)sizeof a == 8 && n == 3) ? 0 : 1; } int main(void) { return f(2); }
