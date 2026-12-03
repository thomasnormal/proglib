/* EXPECT 3 | C17 6.2.2p4: the redeclaration denotes the same object */
int z = 2;
extern int z;
int main(void) { z++; return z; }
