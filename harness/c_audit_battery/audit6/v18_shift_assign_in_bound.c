/* n <<= 2 gives 4. Defined: 5. */
int main(void) { int n = 1; int a[n <<= 2]; a[3] = 1; return n + a[3]; }
