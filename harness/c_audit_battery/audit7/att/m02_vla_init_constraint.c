/* EXPECT CE. A non-empty initializer for a VLA violates 6.7.10p4 (C23). */
int main(void) { int n = 3; int a[n] = {1}; return a[0]; }
