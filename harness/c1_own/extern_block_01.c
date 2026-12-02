int shared_1 = 4;
int main(void) { extern int shared_1; int a[shared_1]; return (int)(sizeof a / sizeof a[0]); }
