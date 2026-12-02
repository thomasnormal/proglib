/* EXPECT 2. One past the end is a valid pointer. */
int main(void) { int n = 3; int b[2][3] = {{0}}; int (*p)[n] = b; int (*e)[n] = p + 2; return (int)(e - p); }
