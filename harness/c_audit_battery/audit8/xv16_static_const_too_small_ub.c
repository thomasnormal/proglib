/* EXPECT UB | C17 6.7.6.3p7: [static 3] with a 2-element argument */
int f(int a[static 3]) { return a[0]; }
int main(void) { int b[2] = {4, 5}; return f(b); }
