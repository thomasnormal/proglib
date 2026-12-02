/* EXPECT 128. -s with s == -32768 is 32768 after promotion; 128 KiB array. */
int main(void) { short s = -32768; char a[-s]; a[0] = 0; return (int)(sizeof a / 256); }
