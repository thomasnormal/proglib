/* EXPECT 3. (int (*)[n])b with n == 3 then index: stride 3. */
int main(void) { int n = 3; int b[6] = {0, 1, 2, 3, 4, 5}; return ((int (*)[n])b)[1][0]; }
