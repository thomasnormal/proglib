/* EXPECT 65. sizeof(int[n++]): the size expression is evaluated (6.5.3.4p2). */
int main(void) { int n = 5; int s = (int)sizeof(int[n++]); return n * 10 + s / 4; }
