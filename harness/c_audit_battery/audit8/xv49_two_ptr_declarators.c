/* EXPECT 7 | C17 6.7.6p3: the first declarator's n = 3 completes before the second */
int main(void) { int n = 1; int (*p)[n = 3] = 0, (*q)[n + 1] = 0; return (int)(sizeof *p + sizeof *q) / 4; }
