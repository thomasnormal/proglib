/* EXPECT UB. Division by zero in a pointer-to-VLA bound (6.5.5p5). */
int main(void) { int z = 0; int (*p)[1 / z + 1] = 0; (void)p; return 1; }
