/* EXPECT 24. A VLA typedef is evaluated each time its declaration is reached (C17 6.7.8p3). */
int main(void) { int s = 0; for (int i = 1; i <= 3; i++) { typedef int T[i]; T a; a[0] = 0; s += (int)sizeof a; } return s; }
