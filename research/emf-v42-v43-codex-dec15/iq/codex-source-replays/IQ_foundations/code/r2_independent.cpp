// Additional CPU regression, not used for mathematical certification.
// For uniform additive channel and linear checks, translate the old word
// to zero and transform the signs of the Gaussian observations accordingly.
// Search assignment lists in increasing coordinate confidence, no DP table.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
#include <stdexcept>
using U=std::uint64_t;
using H=std::uint16_t;
static constexpr int N=384;
static constexpr U trials=131072;
static constexpr U seed=0xf10e42a99a1db000ULL;
std::mt19937_64 gen(seed);
std::array<H,N> cols{};
static double unif() { return (static_cast<double>(gen()>>12)+.5)*0x1p-52; }
static int index_in(int n){
    U k=static_cast<U>(n),cut=(U(0)-k)%k;
    while(true){U z=gen();if(z>=cut)return static_cast<int>(z%k);}
}
static double gaussian(){
    static bool have=false;
    static double other=0;
    if(have){have=false;return other;}
    double a=6.283185307179586476925286766559*unif();
    double r=std::sqrt(-2.*std::log(unif()));
    other=r*std::sin(a);have=true;
    return r*std::cos(a);
}
struct Cost {double c;H h;bool operator<(const Cost&o)const{return c<o.c;}};
static bool dfs(const Cost *u,const Cost *end,double budget,H key){
    if(!key)return true;
    for(;u<end&&u->c<=budget;++u)
        if(dfs(u+1,end,budget-u->c,H(key^u->h)))return true;
    return false;
}
static bool fresh(H target,int i=-1,int j=-1,int di=0,int dj=0){
    Cost each[N];int n=0;
    for(int k=0;k<N;++k){
        const int edit=k/2==i?di:(k/2==j?dj:0);
        double y=std::sqrt(8.)+gaussian();
        if(edit&(1<<(k&1)))y=-y;
        if(y<0.)target^=cols[k];
        if(std::abs(y)<=1.7)each[n++]={std::abs(y),cols[k]};
    }
    std::sort(each,each+n);
    return dfs(each,each+n,1.7,target);
}
int main(){
    for(int k=0;k<N;++k){
        int val;
        if(!(std::cin>>val)||val<0||val>=65536)throw std::runtime_error("bad column");
        cols[k]=H(val);
    }
    U misses=0,undesired=0,older=0;
    for(U it=0;it<trials;++it){
        H label=0;
        for(int k=0;k<N;++k)if(gaussian()+std::sqrt(24.)<0)label^=cols[k];
        older+=label!=0;
        misses+=!fresh(label);
        const int i=index_in(192);
        int j=index_in(191);
        j+=j>=i;
        const int di=index_in(3)+1;
        const int dj=index_in(3)+1;
        undesired+=fresh(label,i,j,di,dj);
    }
    std::cout<<"scope=CPU synthetic sufficient statistics, no action on archived models\n"
             <<"seed=0x"<<std::hex<<seed<<std::dec<<"\n"
             <<"mothers="<<trials<<"\n"
             <<"old_label_nonzero="<<older<<"\n"
             <<"miss="<<misses<<"\n"
             <<"false_accept="<<undesired<<"\n";
}
