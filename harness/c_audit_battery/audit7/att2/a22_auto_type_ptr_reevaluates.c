/* EXPECT 4. p's type is int (*)[3] taken from a; n++ is not evaluated again. */
int main(void) { int n = 3; int a[n++]; a[0] = 0; __auto_type p = &a; (void)p; return n; }
