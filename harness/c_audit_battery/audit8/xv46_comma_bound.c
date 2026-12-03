/* EXPECT 26 | C17 6.5.17: the comma operator sequences n++ before n * 3 */
int main(void) { int n = 1; int a[(n++, n * 3)]; a[0] = 0; return (int)(sizeof a / sizeof a[0]) + n * 10; }
