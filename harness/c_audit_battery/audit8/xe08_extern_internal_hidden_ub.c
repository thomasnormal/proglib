/* EXPECT UB | C17 6.2.2p4 gives the extern external linkage while x has internal linkage: 6.2.2p7 undefined */
static int x = 4;
int main(void) { int x = 5; { extern int x; return x; } }
