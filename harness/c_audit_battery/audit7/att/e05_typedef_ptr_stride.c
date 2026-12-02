/* EXPECT 3. Stride of P is 3 ints, fixed at the typedef. */
int main(void) { int n = 3; typedef int (*P)[n]; n = 9; int b[2][3] = {{0}}; P p = b; p++; return (int)(*p - b[0]); }
