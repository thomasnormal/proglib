/* EXPECT UB. unsigned char k = 255; bound k + 1u is 256; but k += 1 stores 0: bound 0 (audit-6 v08 shape, pointer form). */
int main(void) { unsigned char k = 255; int (*p)[k += 1] = 0; (void)p; return 1; }
