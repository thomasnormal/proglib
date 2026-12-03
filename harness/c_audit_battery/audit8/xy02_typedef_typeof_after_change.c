/* EXPECT 12 | C17 6.7.8p3, C23 6.7.2.5: T is a's type, 3 elements */
int main(void) { int n = 3; int a[n]; typedef __typeof__(a) T; n = 9; T b; return (int)sizeof b; }
