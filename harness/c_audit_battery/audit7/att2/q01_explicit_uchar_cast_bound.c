/* EXPECT 1. (unsigned char)k with k == 300 is 44 (6.3.1.3p2): the array has 44 elements. */
int main(void) { int k = 300; int a[(unsigned char)k]; a[0] = 0; return (int)(sizeof a / sizeof a[0]) == 44; }
