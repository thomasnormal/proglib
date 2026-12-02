/* EXPECT 5. Cast with n++: n becomes 5. */
int main(void) { int n = 4; int b[2][4] = {{0}}; int (*p)[4] = (int (*)[n++])b; (void)p; return n; }
