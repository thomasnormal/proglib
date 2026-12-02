/* EXPECT 3. */
int main(void) { int n = 3; int a[n]; a[0] = 0; int *q = a + n; return (int)(q - a); }
