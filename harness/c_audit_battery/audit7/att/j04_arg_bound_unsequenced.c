/* EXPECT UB/UNSPEC. Argument 1 writes n; argument 2's cast type reads n in its size expression, which sets the stride. Arguments are unsequenced (6.5p2, 6.5.2.2p10): 11 or 12. */
int f(int a, long d) { return a * 10 + (int)d; }
int main(void) { int n = 1; char buf[8] = {0}; return f(n++, (char *)((char (*)[n])buf + 1) - buf); }
