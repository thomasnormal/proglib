int f(int n, int a[static 1]) { return a[1]; }
int main(void) { int a[4] = {0}; a[1] = 25; return f(4, a); }
