/* EXPECT 5. int (*p)[n] over a flat int array viewed as rows of n. */
int main(void) { int n = 2; int b[6] = {0, 1, 2, 3, 4, 5}; int (*p)[n] = (int (*)[n])b; return p[2][1]; }
