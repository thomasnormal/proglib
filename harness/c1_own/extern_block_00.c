int shared_0 = 3;
int main(void) { extern int shared_0; int a[shared_0]; return (int)(sizeof a / sizeof a[0]); }
