/* EXPECT 73 | C17 6.2.2p4: extern x in g is the file-scope x, not f's static x */
int f(void) { static int x = 7; return x; }
int x = 3;
int g(void) { extern int x; return x; }
int main(void) { return f() * 10 + g(); }
