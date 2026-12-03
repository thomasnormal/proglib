/* EXPECT 12 | C23 6.7.2.5, 6.7.6.2p5 */
int main(void) { int n = 3; int a[n]; __typeof__(a) *pb = &a; n = 1; return (int)sizeof *pb; }
