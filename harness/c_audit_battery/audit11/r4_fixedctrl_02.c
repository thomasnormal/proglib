/* EXPECT 0 */
int f(int n) { int a[n+4]; int b[4]; return ((int)sizeof a == (n+4)*4 && (int)sizeof b == 16 && (int)sizeof(int) == 4) ? 0 : 1; } int main(void) { return f(2); }
