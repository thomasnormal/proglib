int f(int n, int a[static 1]) { return a[1]; }
int main(void) { int a[6] = {0}; a[1] = 27; return f(6, a); }
