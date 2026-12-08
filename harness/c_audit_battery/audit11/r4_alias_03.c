/* EXPECT 0 */
int f(int n) { typedef int A[n+4]; A a; int *p = a; return ((int)sizeof a == (n+4)*4 && (int)sizeof *p == 4) ? 0 : 1; } int main(void) { return f(2); }
