/* EXPECT 3 | C17 6.2.1p4: the bound n is the parameter, not the file-scope n */
int n = 100;
int f(int n) { int a[n]; a[0] = 0; return (int)(sizeof a / sizeof a[0]); }
int main(void) { return f(3); }
