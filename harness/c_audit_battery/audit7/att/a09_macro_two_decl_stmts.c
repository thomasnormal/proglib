/* EXPECT 32. Same as a07 but separate declarations inside one macro. */
#define DECL int m = 2; int n = 3;
#define B (m + n * 10)
int main(void) { DECL int a[B]; a[0] = 0; return (int)(sizeof a / sizeof a[0]); }
