/* The bound c ? n++ : 5 is evaluated: n becomes 3. Defined: 3. */
int main(void) { int n = 2, c = 1; int a[c ? n++ : 5]; a[0] = 0; return n; }
