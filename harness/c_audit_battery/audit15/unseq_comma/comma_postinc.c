/* EXPECT 2 | C23 6.5.16p3, 6.5.17: comma sequences x++ before the outer store. */
int main(void) { int x = 0; x = (x++, 2); return x; }
