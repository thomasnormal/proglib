int f(int n, int a[static 1]) { return a[1]; }
int main(void) { int a[3] = {0}; a[1] = 24; return f(3, a); }
