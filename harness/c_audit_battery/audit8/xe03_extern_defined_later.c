/* EXPECT 9 | C17 6.2.2p4, 6.9.2: the later definition is the object */
int main(void) { extern int y; return y; }
int y = 9;
