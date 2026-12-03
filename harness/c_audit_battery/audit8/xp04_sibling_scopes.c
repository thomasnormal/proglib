/* EXPECT 32 | C17 6.2.1p4: each block's n is its own object */
int main(void) { int r = 0; { int n = 3; int a[n]; r += (int)sizeof a; } { int n = 5; int a[n]; r += (int)sizeof a; } return r; }
