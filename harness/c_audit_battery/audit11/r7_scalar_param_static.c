int f(int n, int a[static 3]){return (int)sizeof a;} int main(void){int a[3]; return f(3,a)==8?0:1;}
