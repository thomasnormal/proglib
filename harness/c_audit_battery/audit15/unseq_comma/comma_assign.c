/* EXPECT 2 | C23 6.5.16p3, 6.5.17: comma sequences the inner assignment. */
int main(void) { int x = 0; x = (x = 1, 2); return x; }
