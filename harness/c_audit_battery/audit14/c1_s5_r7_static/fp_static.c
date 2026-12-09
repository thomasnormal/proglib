/* EXPECT 0 */
int apply(int (*p)(int a[static 2])) { return 0; }
int callee(int a[static 2]) { return a[0] ? 0 : 0; }
int main(void) { return apply(callee); }
