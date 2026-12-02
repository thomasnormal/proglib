/* (unsigned char)258 == 2, a[1] is in range. Defined: 3. */
int main(void) { int n = 258; int a[(unsigned char)n]; a[1] = 3; return a[1]; }
