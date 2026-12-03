/* EXPECT 3 | C17 6.2.2p4: prior visible declaration has no linkage, so extern x is the external x */
int x = 3;
int main(void) { static int x = 7; { extern int x; return x; } }
