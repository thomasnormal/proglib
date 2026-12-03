/* EXPECT 5 | C17 6.9.2p2: the tentative definition and the definition are one object */
int x;
int x = 5;
int main(void) { extern int x; return x; }
