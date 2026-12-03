/* EXPECT 24 | C23 6.7.2.5: arr is 3 elements of a's type (2 ints) */
int main(void) { int n = 2; int a[n]; __typeof__(a) arr[3]; return (int)sizeof arr; }
