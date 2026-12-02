// CLASS: defined=4 (bound evaluated at the typedef, 6.7.8p3)
int main(void) { int n = 3; typedef int V[n += 1]; V *p = 0; (void)p; return n; }
