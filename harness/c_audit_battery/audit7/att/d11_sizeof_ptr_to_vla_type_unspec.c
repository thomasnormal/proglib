/* EXPECT UNSPEC. sizeof(int (*)[n++]): changing n would not change the result, so whether n++ is evaluated is unspecified (6.7.6.2p5). */
int main(void) { int n = 1; int s = (int)sizeof(int (*)[n++]); return n * 10 + s; }
