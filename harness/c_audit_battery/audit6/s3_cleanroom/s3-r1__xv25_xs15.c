#include <stdio.h>
int main(void) { int n=8; int a[(n++, n)]; printf("%zu %d\n", sizeof a, n); return 0; }
