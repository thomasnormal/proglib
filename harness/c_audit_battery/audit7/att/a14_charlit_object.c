/* EXPECT 23. VLA object whose bound contains a character literal. */
int main(void) { int n = 2; int a[n++ + 'a' - 'a']; a[0] = 0; return n * 10 - 10 + (int)(sizeof a / sizeof a[0]) + 1; }
