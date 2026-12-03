/* EXPECT 4 | C17 6.2.4p3: one object shared by every activation */
int f(int n) { static int depth = 0; depth++; if (n) f(n - 1); return depth; }
int main(void) { return f(3); }
