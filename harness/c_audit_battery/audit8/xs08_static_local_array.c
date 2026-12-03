/* EXPECT 3 | C17 6.2.4p3, 6.7.9p10: zero-initialized once */
int f(void) { static int a[3]; return ++a[1]; }
int main(void) { f(); f(); return f(); }
