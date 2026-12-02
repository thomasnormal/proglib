// CLASS: defined=6
int main(void) { int n = 3; int v[16]; void *q = (int (*)[n *= 2])v; (void)q; return n; }
