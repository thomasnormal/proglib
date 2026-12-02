// CLASS: defined=4
int main(void) { int n = 2, m = 3; int v[64]; void *q = (int (*)[n][m++])v; (void)q; return m; }
