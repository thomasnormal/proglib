#include <stdio.h>
int main(void) { int n=3; int a[n++]; printf("%zu %d\n", sizeof a, n); return 0; }
