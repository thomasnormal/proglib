/* EXPECT REFUSE | C23 6.5p2: x++ and the outer assignment are unsequenced. */
int main(void) { int x = 0; x = x++ + 1; return x; }
