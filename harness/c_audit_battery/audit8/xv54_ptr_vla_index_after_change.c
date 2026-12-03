/* EXPECT 5 | C17 6.7.6.2p5, 6.5.2.1: p[2][1] is buf[5] */
int main(void) { int n = 2; int buf[6] = {0, 1, 2, 3, 4, 5}; int (*p)[n] = (int (*)[n])buf; n = 3; return p[2][1]; }
