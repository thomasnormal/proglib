/* EXPECT 1. */
int main(void) { int n = 3; int b[2][3] = {{0}}; int (*p)[n] = b; int (*q)[n] = b + 1; return (int)(q - p); }
