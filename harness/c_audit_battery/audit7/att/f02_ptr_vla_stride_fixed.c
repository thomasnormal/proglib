/* EXPECT 4. The stride stays 3 ints after n changes. */
int main(void) { int n = 3; int b[2][3] = {{1, 2, 3}, {4, 5, 6}}; int (*p)[n] = b; n = 1; return p[1][0]; }
