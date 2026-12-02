int main(void) { int n = 3; int a[n]; __typeof__(a) b; return (int)(sizeof b / sizeof b[0]); }
