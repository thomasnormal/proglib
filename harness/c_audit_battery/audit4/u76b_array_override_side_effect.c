int g;
int f(void) { g = 1; return 0; }
int main(void) { int a[2] = {[0] = f(), [0] = 1}; return g * 10 + a[0]; }
