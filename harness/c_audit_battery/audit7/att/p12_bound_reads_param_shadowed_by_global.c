/* EXPECT 12. */
int n = 100;
int f(int n) { int a[n]; a[0] = 0; return (int)sizeof a; }
int main(void) { return f(3); }
