/* EXPECT 3 | C17 6.5.6p8 */
int main(void) { long long a[2] = {1, 2}; long long *p = a; return (int)(p[1] + *(p + 0)); }
