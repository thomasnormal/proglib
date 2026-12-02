/* EXPECT 46. typedef int T[n++] evaluated once; sizeof(T) twice does not re-run n++. */
int main(void) { int n = 3; typedef int T[n++]; int a = (int)sizeof(T), b = (int)sizeof(T); return n * 10 + (a + b) / 4; }
