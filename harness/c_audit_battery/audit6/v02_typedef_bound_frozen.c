/* The typedef's array size is fixed when the typedef is reached (n = 10); a[5] is in range. Defined: 10. */
int main(void) { int n = 10; typedef int V[n]; n = 3; V a; a[5] = 7; return a[5] + n; }
