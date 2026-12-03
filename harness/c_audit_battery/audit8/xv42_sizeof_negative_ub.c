/* EXPECT UB | C17 6.5.3.4p2, 6.7.6.2p5: sizeof(int[-2]) evaluates a negative size */
int main(void) { int n = -2; int s = (int)sizeof(int[n]); return s != 0; }
