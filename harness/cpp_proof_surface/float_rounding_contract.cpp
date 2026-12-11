float fused(float a, float b, float c) { return __builtin_fmaf(a, b, c); }
int mode() { return __builtin_flt_rounds(); }
int main() { return 0; }
