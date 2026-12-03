/* EXPECT 4 | C17 6.3.1.3p3 implementation-defined (-1 on both oracles' x86-64 ABI): bound 1 */
int main(void) { unsigned char k = 255; int a[(signed char)k + 2]; a[0] = 0; return (int)sizeof a; }
