/* EXPECT UB. Static pointer-to-VLA declaration with bound 0 (6.7.6.2p5). */
int main(void) { int n = 0; static int (*p)[n]; (void)p; return 1; }
