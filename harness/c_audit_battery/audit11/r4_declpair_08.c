/* EXPECT 0 */
int f(int n) { int a[n++]; int b[n++]; return ((int)sizeof a == 8 && (int)sizeof b == 12 && n == 4) ? 0 : 1; } int main(void) { return f(2); }
