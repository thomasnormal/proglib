/* EXPECT 0 | C17 6.2.4p3, 6.7.9p10: a static int without initializer starts at 0, once */
static int g[4];
static int next(void) { static int i; return g[i++]; }
int main(void) { g[0] = 0; g[1] = 0; return next() + next() + (next() == 0 ? 0 : 1); }
