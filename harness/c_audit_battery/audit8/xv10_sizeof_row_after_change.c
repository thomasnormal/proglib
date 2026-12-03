/* EXPECT 8 | C17 6.7.6.2p5: p's element type int[n] was fixed at the declarator (n == 2) */
int main(void) { int n = 2; int buf[3][2] = {{0}}; int (*p)[n] = buf; n = 5; return (int)sizeof(p[1]); }
