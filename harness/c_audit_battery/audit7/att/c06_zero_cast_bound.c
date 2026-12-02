/* EXPECT UB. Cast to int (*)[n] with n == 0: the size expression is evaluated with the cast and is 0 (6.7.6.2p5). */
int main(void) { int n = 0; int b[1] = {7}; return **(int (*)[n])b; }
