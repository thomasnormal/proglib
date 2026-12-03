/* EXPECT 24 | C17 6.5.6p8, 6.7.6.2p5: the cast's bound n per iteration */
int main(void) { int buf[12] = {0}; int s = 0; for (int n = 1; n <= 3; n++) { int (*p)[n] = (int (*)[n])buf; s += (int)((char *)(p + 1) - (char *)p); } return s; }
