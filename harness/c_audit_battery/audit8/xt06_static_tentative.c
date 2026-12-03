/* EXPECT 8 | C17 6.9.2p2: static tentative definitions are one object */
static int w;
int bump(void) { return w += 4; }
static int w;
int main(void) { bump(); return bump(); }
