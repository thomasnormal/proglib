/* EXPECT 24. sizeof of a loop VLA. */
int main(void) { int s = 0; for (int i = 1; i <= 3; i++) { int a[i]; a[0] = 0; s += (int)sizeof(a); } return s; }
