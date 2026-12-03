/* EXPECT 45 | C17 6.2.2p4: the VLA bound n is the file-scope n through the extern */
int n = 4;
int main(void) { int n = 9; { extern int n; int a[n + 1]; return (int)(sizeof a / sizeof a[0]) * 9; } }
