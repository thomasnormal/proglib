#include <stdio.h>
int main(void) { int n=2; typedef int V[n++]; V a; printf("%zu %d\n", sizeof a, n); return 0; }
