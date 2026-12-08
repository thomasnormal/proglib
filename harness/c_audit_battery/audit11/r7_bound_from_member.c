struct S{int n;}; int main(void){struct S s={3}; int a[s.n]; return sizeof a==12?0:1;}
