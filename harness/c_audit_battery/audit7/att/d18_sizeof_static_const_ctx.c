/* EXPECT CE. sizeof of a VLA type is not an integer constant expression (6.6p6); static initializer needs one. */
int main(void) { int n = 3; static int x = sizeof(int[n]); return x; }
