/* EXPECT 3 | C23 6.7.2.5, 6.7.6.2p5: the declaration evaluates n++ once */
int main(void) { int n = 2; __typeof__(int (*)[n++]) q = 0; (void)q; return n; }
