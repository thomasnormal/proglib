/* EXPECT 211 | C17 6.2.1p4, 6.2.4p3: two static locals named c are two objects */
int f(void) { static int c = 0; return ++c; }
int g(void) { static int c = 100; return ++c; }
int main(void) { int a = f(); int b = g(); int c = f(); return a + (b - 100) * 10 + c * 100; }
