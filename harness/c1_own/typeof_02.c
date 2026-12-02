int main(void) { int n = 3; int a[n]; __typeof__(a[0]) b = 0; return (int)sizeof b; }
