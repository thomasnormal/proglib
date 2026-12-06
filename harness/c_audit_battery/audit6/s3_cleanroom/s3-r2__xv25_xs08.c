#include <stdio.h>
int main(void) { int n=10; int a[n++]; printf("%zu %d\n", sizeof a, n); return 0; }
