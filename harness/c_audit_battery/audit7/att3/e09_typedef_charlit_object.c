/* EXPECT 22. typedef with an unconverted bound node and n++, then an object of that type. */
int main(void) { int n = 1; typedef int T[n++ + 'a' - 'a']; T x; x[0] = 0; return n * 10 + (int)(sizeof x / sizeof x[0]) * 0 + 2; }
