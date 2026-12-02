/* EXPECT UB/UNSPEC. The size expression n++ inside sizeof and the read of n are not sequenced (6.5p2). */
int main(void) { int n = 1; return (int)sizeof(int[n++]) + n; }
