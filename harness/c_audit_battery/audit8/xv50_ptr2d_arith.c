/* EXPECT 36 | C17 6.5.6p8: strides of int[m][n] (24) and int[n] (12) */
int main(void) { int n = 3, m = 2; int buf[12] = {0}; int (*q)[m][n] = (int (*)[m][n])buf; return (int)((char *)(q + 1) - (char *)q) + (int)((char *)(q[0] + 1) - (char *)q[0]); }
