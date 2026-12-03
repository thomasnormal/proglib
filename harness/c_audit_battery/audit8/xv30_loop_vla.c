/* EXPECT 30 | C17 6.8p3, 6.2.4p7: the bound is re-evaluated each iteration */
int main(void) { int s = 0; for (int i = 1; i <= 4; i++) { int a[i]; a[i - 1] = i; s += (int)(sizeof a / sizeof a[0]) * a[i - 1]; } return s; }
