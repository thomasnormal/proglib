/* EXPECT 21 | C17 6.5.2.2 */
static int one(void) { return 1; }
static int two(void) { return 2; }
int main(void) { int (*fs[2])(void) = {one, two}; return fs[1]() * 10 + fs[0](); }
