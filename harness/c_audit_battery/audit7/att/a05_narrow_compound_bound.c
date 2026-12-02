/* EXPECT 8. k += 10 on unsigned char wraps to 4 (6.5.16.2, 6.3.1.3p2); bound 4. */
int main(void) { unsigned char k = 250; int a[k += 10]; a[0] = 0; return k + (int)(sizeof a / sizeof a[0]); }
