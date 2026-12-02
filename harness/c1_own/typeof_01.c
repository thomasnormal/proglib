int main(void) { int n = 3; int a[n]; int (*p)[n] = &a; __typeof__(*p) b; return (int)(sizeof b / sizeof b[0]); }
