/* EXPECT 37 | C17 6.2.2p4: as e04 with the static local declared after g */
int x = 3;
int g(void) { extern int x; return x; }
int h(void) { static int x = 7; return x; }
int main(void) { return g() * 10 + h(); }
