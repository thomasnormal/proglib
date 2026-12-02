int f(int n, int a[static 1]) { return a[3]; }
int main(void) { int a[6] = {0}; a[3] = 23; return f(6, a); }
