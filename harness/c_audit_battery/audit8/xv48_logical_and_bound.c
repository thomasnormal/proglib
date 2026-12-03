/* EXPECT 32 | C17 6.5.13p4: m++ is not evaluated */
int main(void) { int n = 0, m = 3; int a[(n && m++) + 2]; a[0] = 0; return m * 10 + (int)(sizeof a / sizeof a[0]); }
