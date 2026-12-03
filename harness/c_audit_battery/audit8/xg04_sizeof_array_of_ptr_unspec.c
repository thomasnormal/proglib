/* EXPECT UNSPEC | C17 6.7.6.2p5: sizeof(int (*[2])[n++]) does not depend on n: 18 or 19 */
int main(void) { int n = 2; int s = (int)sizeof(int (*[2])[n++]); return s + n; }
