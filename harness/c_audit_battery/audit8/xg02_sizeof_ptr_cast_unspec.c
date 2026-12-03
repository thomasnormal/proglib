/* EXPECT UNSPEC | C17 6.7.6.2p5: changing n does not change the sizeof result: 10 or 11 */
int main(void) { int n = 2; int s = (int)sizeof((int (*)[n++])0); return s + n; }
