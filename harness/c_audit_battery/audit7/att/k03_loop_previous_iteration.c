/* EXPECT UB. Pointer to the previous iteration's VLA. */
int main(void) { int *p = 0, r = 0; for (int i = 1; i <= 2; i++) { int a[i]; if (p) r = *p; a[0] = 9; p = a; } return r; }
