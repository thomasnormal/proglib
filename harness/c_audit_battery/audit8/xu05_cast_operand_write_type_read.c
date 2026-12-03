/* EXPECT UB | C17 6.8p4, 6.5p2, 6.7.6.2p5: the operand's n = 0 and the type's read of n are unordered; one order gives bound 0 */
int main(void) { int n = 2; char buf[8]; char *q = (char *)(char (*)[n])(buf + (n = 0)); return (int)(q - buf) + 7; }
