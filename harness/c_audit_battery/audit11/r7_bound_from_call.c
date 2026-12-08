int get(void){return 3;} int main(void){int a[get()]; return sizeof a==12?0:1;}
