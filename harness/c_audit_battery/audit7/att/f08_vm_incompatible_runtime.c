/* EXPECT UB. int (*)[4] initialised from int (*)[3]: compatible types required, sizes differ at run time (6.7.6.2p6). */
int main(void) { int n = 4; int b[2][3] = {{1, 2, 3}, {4, 5, 6}}; int (*p)[n] = b; return p[1][0]; }
