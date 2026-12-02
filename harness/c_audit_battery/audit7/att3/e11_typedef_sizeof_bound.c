/* EXPECT 2. A typedef whose bound contains sizeof(int) and n++. */
int main(void) { int n = 1; typedef int (*P)[n++ * (int)sizeof(int)]; return n; }
