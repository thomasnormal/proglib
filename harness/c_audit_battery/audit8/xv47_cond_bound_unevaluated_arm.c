/* EXPECT 52 | C17 6.5.15p4: only the chosen arm is evaluated */
int main(void) { int n = 2, m = 5; int a[n > 1 ? n : m++]; a[0] = 0; return m * 10 + (int)(sizeof a / sizeof a[0]); }
