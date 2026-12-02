/* EXPECT 21. A typedef V in an uncalled function must not affect main's V (audit-6 v03/p15). */
void g(int m) { typedef int V[m++]; V x; x[0] = 0; (void)x; }
int main(void) { int n = 1; typedef int V[n++]; V a; a[0] = 0; return n * 10 + (int)(sizeof a / 4); }
