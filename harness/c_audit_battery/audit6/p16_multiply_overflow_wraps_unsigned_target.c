/* 70000 * 70000 overflows int: undefined (6.5p5). */
int main(void) { int a = 70000; unsigned n = 0; int (*p)[(n = a * a) % 7 + 1] = 0; (void)p; return (int)(n & 0xff); }
