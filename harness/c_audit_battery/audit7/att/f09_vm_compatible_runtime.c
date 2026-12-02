/* EXPECT 4. Same with n == 3: defined. */
int main(void) { int n = 3; int b[2][3] = {{1, 2, 3}, {4, 5, 6}}; int (*p)[n] = b; return p[1][0]; }
