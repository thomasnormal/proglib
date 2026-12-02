int f(int n, int a[static 1]) { return a[2]; }
int main(void) { int a[5] = {0}; a[2] = 22; return f(5, a); }
