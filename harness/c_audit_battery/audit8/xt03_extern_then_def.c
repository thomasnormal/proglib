/* EXPECT 6 | C17 6.2.2p4, 6.9.2: extern declaration and later definition are one object */
extern int y;
int f(void) { return y; }
int y = 6;
int main(void) { return f(); }
