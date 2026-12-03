/* EXPECT 23 | C17 6.7.6p3: the end of a full declarator is a sequence point */
int main(void) { int n = 2; int a[n++], b[n]; a[0] = b[0] = 0; return (int)(sizeof a / sizeof a[0]) * 10 + (int)(sizeof b / sizeof b[0]); }
