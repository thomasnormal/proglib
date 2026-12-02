/* EXPECT 28. The block-scope extern n refers to the file-scope n (7), hiding the local n (3). */
int n = 7;
int main(void) { int n = 3; (void)n; { extern int n; return (int)sizeof(int[n]); } }
