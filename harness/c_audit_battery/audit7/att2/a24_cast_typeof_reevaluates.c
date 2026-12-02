/* EXPECT 4. A cast to typeof(&a) writes no size expression. */
int main(void) { int n = 3; int a[n++]; a[0] = 0; void *v = (typeof(&a))a; (void)v; return n; }
