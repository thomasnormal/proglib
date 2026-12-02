/* EXPECT UB. On the second iteration a has 2 elements; a[2] is out of bounds (6.5.6p8). */
int main(void) { int s = 0; for (int i = 3; i >= 1; i--) { int a[i]; a[2] = i; s += a[2]; } return s; }
