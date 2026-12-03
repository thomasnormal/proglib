/* EXPECT UB | C17 6.7.6.2p5: the outer bound z of the declarator is 0 */
int main(void) { int z = 0; int (*p)[z][1] = 0; return p == 0; }
