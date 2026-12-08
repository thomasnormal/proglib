/* EXPECT 0 */
int f(int n) { typedef int A[n+2]; A a; int *p = a; return ((int)sizeof a == (n+2)*4 && (int)sizeof *p == 4) ? 0 : 1; } int main(void) { return f(2); }
