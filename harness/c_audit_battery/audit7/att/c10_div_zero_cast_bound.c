/* EXPECT UB. Division by zero in a cast's size expression, which is evaluated with the cast. */
int main(void) { int z = 0; int b[2] = {5, 6}; return (*(int (*)[1 / z + 1])b)[0]; }
