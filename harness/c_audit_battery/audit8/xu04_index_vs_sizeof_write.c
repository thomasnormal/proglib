/* EXPECT UB | C17 6.5.16p3, 6.5p2: the read of n in a[n] and n++ are unsequenced */
int main(void) { int n = 1; int a[4] = {0}; a[n] = (int)sizeof(int[n++]); return a[1] * 10 + a[2] + n; }
