/* EXPECT 0. */
#include <string.h>
int main(void) { int n = 3; int a[n]; memset(a, 0, sizeof a); return a[2]; }
