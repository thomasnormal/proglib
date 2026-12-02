int f(int n, int a[static 1]) { return a[0]; }
int main(void) { int a[3] = {0}; a[0] = 20; return f(3, a); }
