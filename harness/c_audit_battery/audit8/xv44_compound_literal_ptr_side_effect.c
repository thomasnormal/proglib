/* EXPECT 4 | C17 6.5.2.5, 6.8p4: the compound literal's type evaluates n++ once */
int main(void) { int n = 2; void *v = (int (*)[n++]){0}; return n + (v == 0); }
