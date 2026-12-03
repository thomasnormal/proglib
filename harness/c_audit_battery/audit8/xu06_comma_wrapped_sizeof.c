/* EXPECT UNSPEC | C17 6.5p2: the comma sequences inside, not against the outer read: 5 or 6 */
int main(void) { int n = 1; int r = ((void)0, (int)sizeof(int[n++])) + n; return r; }
