#include <stdio.h>
int main(void) { int n=2; int a[(n++, n)]; printf("%zu %d\n", sizeof a, n); return 0; }
