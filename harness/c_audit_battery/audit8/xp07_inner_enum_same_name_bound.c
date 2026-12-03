/* EXPECT 48 | C17 6.2.1p4: the inner constant N hides the outer one; both bounds are VLA bounds */
enum { N = 3 };
int main(void) { int m = 1; int a[N + m]; { enum { N = 7 }; int b[N + m]; return (int)(sizeof a / sizeof a[0]) * 10 + (int)(sizeof b / sizeof b[0]); } }
