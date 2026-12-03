/* EXPECT UB | C17 6.7.6.2p5: the cast type's outer size expression z is 0 */
int main(void) { int z = 0, m = 1; int b[2] = {0}; void *q = (int (*)[z][m])b; return q != 0; }
