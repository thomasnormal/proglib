/* EXPECT UNSPEC | C17 6.5.2.2p10, 6.5p2: argument evaluations are unsequenced: 5 or 6 */
static int add(int a, int b) { return a + b; }
int main(void) { int n = 1; return add((int)sizeof(int[n++]), n); }
