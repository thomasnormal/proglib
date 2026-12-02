/* EXPECT 20. m and n in one declaration; bound assigns n (audit-6 p17 as an object). */
int main(void) { int m = 9, n = 0; int a[n = m + 1]; a[0] = 0; return n + (int)(sizeof a / sizeof a[0]); }
