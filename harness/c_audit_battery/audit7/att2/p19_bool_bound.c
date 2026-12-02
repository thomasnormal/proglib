/* EXPECT 4. _Bool bound 1. */
int main(void) { _Bool b = 5; int a[b]; a[0] = 0; return (int)sizeof a; }
