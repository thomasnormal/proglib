/* EXPECT 1. (short)k with k == 65537 is 1 (implementation-defined conversion, GCC/Clang: modulo 2^16). */
int main(void) { int k = 65537; int a[(short)k]; a[0] = 0; return (int)(sizeof a / sizeof a[0]) == 1; }
