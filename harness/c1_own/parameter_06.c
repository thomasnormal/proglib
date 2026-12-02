int f(int n, int a[static 1]) { return a[1]; }
int main(void) { int a[5] = {0}; a[1] = 26; return f(5, a); }
