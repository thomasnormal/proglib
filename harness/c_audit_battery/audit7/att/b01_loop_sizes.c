/* EXPECT 24. A VLA declaration in a loop is evaluated each time it is reached (6.8p3). */
int main(void) { int s = 0; for (int i = 1; i <= 3; i++) { int a[i]; a[0] = 0; s += (int)sizeof a; } return s; }
