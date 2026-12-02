int main(void) { int n = 3; int a[n ? n + 1 : 1]; return (int)(sizeof a / sizeof a[0]); }
