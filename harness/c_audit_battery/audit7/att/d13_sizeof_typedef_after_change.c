/* EXPECT 12. sizeof(T) where T's bound was fixed at the typedef (C17 6.7.8p3). */
int main(void) { int n = 3; typedef int T[n]; n = 5; return (int)sizeof(T); }
