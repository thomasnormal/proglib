/* EXPECT 49 | C17 6.2.1p4: the local K hides the enumeration constant K */
enum { K = 4 };
int main(void) { int r = K; { int K = 9; r = r * 10 + K; } return r; }
