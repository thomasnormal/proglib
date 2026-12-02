/* EXPECT 3. [*] in a prototype, [n][n] in the definition. */
int f(int n, int a[*][*]);
int f(int n, int a[n][n]) { return a[1][0]; }
int main(void) { int b[2][2] = {{1, 2}, {3, 4}}; return f(2, b); }
