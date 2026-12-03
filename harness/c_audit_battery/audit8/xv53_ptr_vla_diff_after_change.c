/* EXPECT 38 | C17 6.7.6.2p5: the stride stays 2 elements after n changes */
int main(void) { int n = 2; int buf[8] = {0}; int (*p)[n] = (int (*)[n])buf; int (*r)[n] = p + 3; n = 4; return (int)(r - p) * 10 + (int)((char *)(p + 1) - (char *)p); }
