/* EXPECT 8 | C17 6.7.6.2p5: as v10 through *(p + 1) */
int main(void) { int n = 2; int buf[3][2] = {{0}}; int (*p)[n] = buf; n = 5; return (int)sizeof(*(p + 1)); }
