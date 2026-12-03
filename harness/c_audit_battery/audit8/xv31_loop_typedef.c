/* EXPECT 123 | C17 6.7.8p3: the typedef's size expression is evaluated each time it is reached */
int main(void) { int s = 0; for (int n = 1; n <= 3; n++) { typedef int T[n]; T x; x[0] = 0; s = s * 10 + (int)(sizeof x / sizeof x[0]); } return s; }
