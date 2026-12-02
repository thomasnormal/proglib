/* Bound b[i++] == 2, i becomes 1. Defined: 15. */
int main(void) { int b[3] = {2, 3, 4}, i = 0; int a[b[i++]]; a[1] = 5; return i * 10 + a[1]; }
