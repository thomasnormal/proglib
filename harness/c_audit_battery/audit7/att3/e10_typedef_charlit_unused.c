/* EXPECT 2. typedef (not pointer) with an unconverted bound node and n++, never used: n++ runs when the typedef is reached (C17 6.7.8p3). */
int main(void) { int n = 1; typedef int T[n++ + 'a' - 'a']; return n; }
