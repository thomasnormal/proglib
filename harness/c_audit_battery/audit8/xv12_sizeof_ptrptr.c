/* EXPECT 20 | C17 6.5.3.4p2: **pp has type int[n] with n == 5 */
int main(void) { int n = 5; int a[5]; int (*p)[n] = &a; int (**pp)[n] = &p; return (int)sizeof(**pp); }
