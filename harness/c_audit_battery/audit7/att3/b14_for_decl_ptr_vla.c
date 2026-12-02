/* EXPECT 23. A pointer-to-VLA declaration in a for-init is evaluated once. */
int main(void) { int n = 1, s = 0; for (int (*p)[n++] = 0, i = 0; i < 3; i++) { (void)p; s++; } return n * 10 + s; }
