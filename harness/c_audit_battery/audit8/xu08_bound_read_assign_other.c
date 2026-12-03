/* EXPECT UNSPEC | C17 6.5p2: 7 or 15 */
int main(void) { int n = 1; int r = (int)sizeof(int[n]) + (n = 3); return r; }
