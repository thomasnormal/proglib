/* EXPECT 3 | C17 6.5.6p9 */
int main(void) { int n = 2; int buf[8] = {0}; int (*p)[n] = (int (*)[n])buf; int (*r)[n] = p + 3; return (int)(r - p); }
