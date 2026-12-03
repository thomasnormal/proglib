/* EXPECT UNSPEC | C17 6.5p2, 6.8p4: n++ in the size expression vs the read of n: 5 or 6 */
int main(void) { int n = 1; return (int)sizeof(int[n++]) * 1 + n; }
