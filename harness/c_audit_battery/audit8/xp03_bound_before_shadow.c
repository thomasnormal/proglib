/* EXPECT 13 | C17 6.2.1p7: the inner n's scope begins after its declarator; the bound is the parameter */
int f(int n) { { int a[n]; int n = 9; return (int)(sizeof a / sizeof a[0]) + n; } }
int main(void) { return f(4); }
