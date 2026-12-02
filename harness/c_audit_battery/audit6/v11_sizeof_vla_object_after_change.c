/* sizeof a uses the size fixed at a's declaration (5 elements). Defined: 5. */
int main(void) { int n = 5; int a[n]; n = 2; a[0] = 0; return (int)(sizeof a / sizeof a[0]); }
