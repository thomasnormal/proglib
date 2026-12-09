/* EXPECT 1 | C23 6.5.16p3, 6.5.17: x++ is sequenced before the right read. */
int main(void) { int x = 0; x = (x++, x); return x; }
