int main(void) { int n = 3; int a[(unsigned)n + 1]; return (int)(sizeof a / sizeof a[0]); }
