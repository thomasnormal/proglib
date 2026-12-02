/* EXPECT UB/UNSPEC. Reading an uninitialised VLA element (indeterminate value). */
int main(void) { int n = 3; int a[n]; return a[1] * 0 + a[1]; }
