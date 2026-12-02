/* EXPECT UB. k + 2 overflows int in the bound (6.5p5). */
#include <limits.h>
int main(void) { int k = INT_MAX; int a[k + 2 - INT_MAX]; a[0] = 0; return (int)(sizeof a / sizeof a[0]); }
