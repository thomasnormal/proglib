/* EXPECT 8 | C23 6.7.2.5 */
int main(void) { int n = 2; int a[n]; __typeof__(__typeof__(a)) b; n = 6; return (int)sizeof b; }
