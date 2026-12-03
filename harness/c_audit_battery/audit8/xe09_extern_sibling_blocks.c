/* EXPECT 5 | C17 6.2.2p4: both externs denote the file-scope g */
int g = 1;
int main(void) { { extern int g; g = 5; } { extern int g; return g; } }
