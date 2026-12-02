/* the bound assigns n + 1 to n (the shape of the lane row), but returns n. Defined: 4. */
int main(void) { int n = 3; int (*p)[n = n + 1] = 0; (void)p; return n; }
