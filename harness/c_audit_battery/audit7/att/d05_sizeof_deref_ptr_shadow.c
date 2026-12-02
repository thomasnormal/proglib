/* EXPECT 12. Same, the bound's n shadowed at the sizeof. */
int main(void) { int n = 3; int b[3] = {0}; int (*p)[n] = &b; { int n = 50; (void)n; return (int)sizeof *p; } }
