/* EXPECT 7 | C17 6.9.2p2: int a[] is completed to int a[1] at the end of the unit */
int a[];
int main(void) { a[0] = 7; return a[0]; }
