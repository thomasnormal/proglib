int f(int n, int a[static 1]) { return a[2]; }
int main(void) { int a[3] = {0}; a[2] = 28; return f(3, a); }
