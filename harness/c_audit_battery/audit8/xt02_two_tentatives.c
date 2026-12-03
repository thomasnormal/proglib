/* EXPECT 4 | C17 6.9.2p2: two tentative definitions are one object */
int x;
int set(void) { x = 4; return 0; }
int x;
int main(void) { set(); return x; }
