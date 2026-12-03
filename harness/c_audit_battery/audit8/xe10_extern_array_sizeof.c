/* EXPECT 7 | C17 6.2.2p4, 6.5.3.4p2 */
int arr[7];
int main(void) { extern int arr[7]; return (int)(sizeof arr / sizeof arr[0]); }
