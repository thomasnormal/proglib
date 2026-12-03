/* EXPECT 34 | C17 6.2.1p4: the inner variable N hides the enumeration constant N */
enum { N = 3 };
int main(void) { int a[N]; { int N = 4; int b[N]; return (int)(sizeof a / sizeof a[0]) * 10 + (int)(sizeof b / sizeof b[0]); } }
