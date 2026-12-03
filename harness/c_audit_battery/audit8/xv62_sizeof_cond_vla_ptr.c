/* EXPECT 8 | C17 6.7.6.2p5, 6.5.15p6: both operands have element type int[n] fixed with n == 2 */
int main(void) { int n = 2; int buf[3][2] = {{0}}; int (*p)[n] = buf; int (*q)[n] = buf; int c = 1; n = 5; return (int)sizeof(*(c ? p : q)); }
