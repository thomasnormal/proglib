/* EXPECT 4. */
int main(void) { int n = 3; int b[2][3] = {{1, 2, 3}, {4, 5, 6}}; int (*p)[n] = b; p += 1; return **p; }
