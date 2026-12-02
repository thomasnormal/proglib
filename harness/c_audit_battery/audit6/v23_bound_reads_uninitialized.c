/* The bound reads an indeterminate automatic object: undefined (6.3.2.1p2). */
int main(void) { int n; int a[n]; (void)a; return 0; }
