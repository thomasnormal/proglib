/* 6.9.1p10: on entry the size expression of a variably modified parameter is evaluated: g becomes 1. Defined: 17. */
int g = 0;
int f(int n, int (*a)[g++ + n]) { return (*a)[0]; }
int main(void) { int x[4] = {7, 0, 0, 0}; int r = f(2, (int (*)[2])x); return g * 10 + r; }
