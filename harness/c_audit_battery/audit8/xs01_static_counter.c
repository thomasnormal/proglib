/* EXPECT 3 | C17 6.2.4p3, 6.7.9p10: static object initialized once */
int f(void) { static int c = 0; return ++c; }
int main(void) { f(); f(); return f(); }
