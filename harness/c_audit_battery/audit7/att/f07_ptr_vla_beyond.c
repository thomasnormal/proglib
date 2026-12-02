/* EXPECT UB. p + 3 is beyond one past the end (6.5.6p8). */
int main(void) { int n = 3; int b[2][3] = {{0}}; int (*p)[n] = b; int (*e)[n] = p + 3; return (int)(e - p); }
