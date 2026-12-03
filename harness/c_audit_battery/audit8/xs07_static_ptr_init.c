/* EXPECT 21 | C17 6.7.9p4, 6.2.4p3: static pointer to a static, initialized once */
int f(void) { static int a = 1; static int *p = &a; return (*p += 10); }
int main(void) { f(); return f(); }
