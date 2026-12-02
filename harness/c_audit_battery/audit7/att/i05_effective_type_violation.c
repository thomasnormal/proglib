/* EXPECT UB. Declared float elements written through an int lvalue (6.5p7). */
int main(void) { int n = 2; float a[n]; a[0] = 1.0f; *(int *)&a[0] = 7; return (int)a[1] * 0 + *(int *)&a[0]; }
