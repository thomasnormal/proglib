/* EXPECT UB. p[2][0] is outside b (6.5.6p8). */
int main(void) { int n = 3; int b[2][3] = {{1, 2, 3}, {4, 5, 6}}; int (*p)[n] = b; return p[2][0]; }
