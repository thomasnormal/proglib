/* EXPECT 44. sizeof(int[2][n++]): the size depends on n, so n++ is evaluated. 2*3*4 = 24; n = 4. */
int main(void) { int n = 3; int s = (int)sizeof(int[2][n++]); return n * 10 + s / 4 - 2; }
