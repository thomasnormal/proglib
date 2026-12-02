/* EXPECT UNSPEC/UB. The cast's size expression n++ and the operand's read of n are not sequenced by the standard. */
int main(void) { int n = 1; char buf[16] = {0}; char *q = (char *)(char (*)[n++])(buf + n); return (int)(q - buf); }
