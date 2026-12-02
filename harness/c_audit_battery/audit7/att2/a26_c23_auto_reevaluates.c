/* EXPECT 4. C23 auto deduces int (*)[3] from &a. */
int main(void) { int n = 3; int a[n++]; a[0] = 0; auto p = &a; (void)p; return n; }
