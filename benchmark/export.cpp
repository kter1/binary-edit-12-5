// DIMACS vertex i represents the 12-bit binary expansion of i-1.
#include <algorithm>
#include <cstdio>
int distance12(int x, int y) {
    int a[13][13];
    for (int i=0; i<=12; ++i) a[i][0]=a[0][i]=i;
    for (int i=1; i<=12; ++i)
        for (int j=1; j<=12; ++j) {
            int mismatch=((x>>(12-i))^(y>>(12-j)))&1;
            a[i][j]=std::min({1+a[i-1][j],1+a[i][j-1],a[i-1][j-1]+mismatch});
        }
    return a[12][12];
}
int main() {
    int edges=0;
    puts("p edge 4096 5046975");
    for (int x=0; x<4096; ++x)
        for (int y=x+1; y<4096; ++y)
            if (distance12(x,y)>=5) {
                ++edges;
                printf("e %d %d\n",x+1,y+1);
            }
    return edges!=5046975 || fflush(stdout)!=0 || ferror(stdout);
}
