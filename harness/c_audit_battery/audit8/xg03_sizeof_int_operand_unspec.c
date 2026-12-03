/* EXPECT UNSPEC | C17 6.7.6.2p5: the cast's size expression is part of sizeof's operand: 6 or 7 */
int main(void) { int n = 2; int s = (int)sizeof(((int (*)[n++])0) == 0); return s + n; }
