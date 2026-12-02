/* EXPECT UB. [static n] with an argument giving access to fewer than n elements (C17 6.7.6.3p7). */
int f(int n, int a[static n]) { return a[0]; }
int main(void) { int b[2] = {1, 2}; return f(3, b); }
