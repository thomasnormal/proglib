/* EXPECT UB | C17 6.5.5p5: division by zero in a size expression */
int main(void) { int z = 0; int (*p)[1 / z] = 0; return p == 0; }
