/* EXPECT 34 | C17 6.8p4: unsequenced size expressions writing different objects */
int main(void) { int n = 2, m = 3; int (*p)[n++][m++] = 0; (void)p; return n * 10 + m; }
