/* the typedef evaluates n++ once; declarations using it do not. Defined: 4. */
int main(void) { int n = 3; typedef int (*PV)[n++]; PV a = 0; PV b = 0; (void)a; (void)b; return n; }
