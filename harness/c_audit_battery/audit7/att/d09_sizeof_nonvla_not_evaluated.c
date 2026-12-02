/* EXPECT 14. sizeof(n++) is not evaluated. */
int main(void) { int n = 1; int s = (int)sizeof(n++); return n * 10 + s; }
