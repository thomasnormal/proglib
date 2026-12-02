int main(void) { int n = 3; int a[(n < 5) + 3]; return (int)(sizeof a / sizeof a[0]); }
