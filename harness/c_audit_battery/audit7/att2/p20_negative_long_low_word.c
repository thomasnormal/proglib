/* EXPECT UB. Bound -4294967295L is negative (6.7.6.2p5) though its low 32 bits are 1. */
int main(void) { long n = -4294967295L; int (*p)[n] = 0; (void)p; return 1; }
