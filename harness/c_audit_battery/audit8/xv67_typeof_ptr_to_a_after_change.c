/* EXPECT 12 | C23 6.7.2.5: *pb has a's type (3 elements), whatever n is now */
int main(void) { int n = 3; int a[n]; n = 1; __typeof__(a) *pb = &a; return (int)sizeof *pb; }
