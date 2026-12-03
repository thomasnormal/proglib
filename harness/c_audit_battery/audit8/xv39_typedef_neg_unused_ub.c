/* EXPECT UB | C17 6.7.8p3, 6.7.6.2p5: the typedef's size expression is evaluated: -1 */
int main(void) { int n = -1; typedef int T[n]; return 3; }
