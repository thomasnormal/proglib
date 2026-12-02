/* EXPECT 2. One pointer-to-VLA declaration produced by a macro. */
#define ONE int (*p)[n++] = 0;
int main(void) { int n = 1; ONE (void)p; return n; }
