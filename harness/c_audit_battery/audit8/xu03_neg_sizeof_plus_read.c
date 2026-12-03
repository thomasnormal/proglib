/* EXPECT UNSPEC | C17 6.5p2, 6.8p4: 7 or 8 */
int main(void) { int n = 1; int r = -(int)sizeof(int[n++]) + n; return r + 10; }
