/* EXPECT 28. Same with a VLA object. */
int n = 7;
int main(void) { int n = 3; (void)n; { extern int n; int a[n]; a[0] = 0; return (int)sizeof a; } }
