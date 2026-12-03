/* EXPECT 52 | C17 6.2.1p4: the static local c hides the file-scope c */
int c = 50;
int f(void) { static int c = 0; return ++c; }
int main(void) { f(); return f() + c; }
