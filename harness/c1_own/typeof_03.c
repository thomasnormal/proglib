int main(void) { int n = 3; __typeof__(int [n]) a; return (int)(sizeof a / sizeof a[0]); }
