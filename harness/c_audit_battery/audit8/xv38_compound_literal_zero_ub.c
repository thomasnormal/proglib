/* EXPECT UB | C17 6.7.6.2p5: the compound literal's pointer-to-VLA bound is 0 */
int main(void) { int n = 0; void *v = (int (*)[n]){0}; return v == 0; }
