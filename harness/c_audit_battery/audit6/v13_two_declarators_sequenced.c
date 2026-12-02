/* 6.7.6p3: the end of a full declarator is a sequence point: a has 2 elements, b has 3. Defined: 43. */
int main(void) { int n = 2; int a[n++], b[n++]; a[1] = 1; b[2] = 2; return n * 10 + a[1] + b[2]; }
