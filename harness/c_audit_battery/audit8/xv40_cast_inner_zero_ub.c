/* EXPECT UB | C17 6.7.6.2p5: the outer bound z of the cast type is 0 */
int main(void) { int z = 0; int b[2] = {0}; void *q = (int (*)[z][1])b; return q != 0; }
