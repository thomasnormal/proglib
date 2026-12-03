/* EXPECT 2 | C17 6.2.1p4: the bound is the inner n */
int f(int n) { { int n = 2; int a[n]; return (int)(sizeof a / sizeof a[0]); } }
int main(void) { return f(7); }
