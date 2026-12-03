/* EXPECT 9 | C17 6.2.4p3: one object for the whole execution */
int *g(void) { static int x = 5; return &x; }
int main(void) { int *p = g(); *p = 9; return *g(); }
