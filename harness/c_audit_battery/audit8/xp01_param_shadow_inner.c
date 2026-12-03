/* EXPECT 38 | C17 6.2.1p4: the inner n hides the parameter only in its block */
int f(int n) { int r = n; { int n = 5; r = r * 10 + n; } return r + n; }
int main(void) { return f(3); }
