// Short cyclic words for incidence.py. All arithmetic here is integer.
// First screen with the lifted spectral bounds for all rotations and reflections.
// The remainder uses an independent direct evaluation with upper rounding.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using U=uint64_t;
using W=unsigned __int128;
constexpr U E=10000000000ULL, Y=1ULL<<36, R=1ULL<<24;
constexpr int labels[]={1,2,4,6,7,8,9,11,13,14};
int revv[10],bitcount[2048];
U atom[23][12], goal[12], rtop;
int n,motif[3],b;
U screened, relabelled;
set<U> direct;
W required;
W power(W x,int k){
    W z=1; while(k-->0) z*=x; return z;
}
W threshold(int len,int count){
    // Ceiling of E^count * (1 - (2/5)^len), count <=3, len <=12.
    return power(E,count)-power(E,count)*power(2,len)/power(5,len);
}
struct Bound{
    W c,a,y;
    bool bad[4];
};
Bound table[5][10000];
int word[12];
int indexof(const int *w,int k){
    int z=0;
    for(int j=0;j<k;j++) z=10*z+w[j];
    return z;
}
bool proof_at(const int *w){
    const auto &u=table[motif[0]][indexof(w,motif[0])];
    const auto &v=table[motif[1]][indexof(w+motif[0],motif[1])];
    W c=u.c*v.c, a=u.a*v.a, y=u.y*v.y;
    if(b==3){
        const auto &s=table[motif[2]][indexof(w+motif[0]+motif[1],motif[2])];
        c*=s.c; a*=s.a; y*=s.y;
    }
    return c+3*(a+y)<required;
}
void consider(){
    screened++;
    U key=power(10,n);
    for(int way=0;way<2;way++){
        int w[24];
        for(int i=0;i<n;i++)
            w[i]=w[i+n]=(way==0?word[i]:revv[word[n-1-i]]);
        for(int i=0;i<n;i++){
            if(proof_at(w+i))return;
            U code=0; for(int j=0;j<n;j++) code=code*10+w[i+j];
            key=min(key,code);
        }
    }
    relabelled++;
    direct.insert(key);
}
void complete(int pos){
    if(n>=9){
        // There are 12-n triples and n-9 quadruples. All quadruples
        // pass the three-block AM-GM test. Any run of 12-n consecutive
        // non-overlapping good triples proves the cycle.
        int k=12-n;
        if(pos>=3*k){
            bool ok=true;
            for(int j=1;j<=k;j++)
                if(table[3][indexof(word+pos-3*j,3)].bad[3])ok=false;
            if(ok)return;
        }
    }
    if(pos==n){consider();return;}
    for(int h=0;h<10;h++){word[pos]=h;complete(pos+1);}
}
U exact_upper(U code){
    for(int j=n-1;j>=0;j--){word[j]=code%10;code/=10;}
    int N=1<<n;
    vector<int> F(N);
    for(int y=0;y<N;y++)for(int j=0;j<n;j++){
        int prev=(y>>((j+n-1)%n))&1;
        int curr=(y>>j)&1;
        int f=(labels[word[j]]>>(2*prev+curr))&1;
        F[y]|=f<<j;
    }
    U z=0;
    vector<U> A(N);
    for(int x=0;x<N;x++){
        for(int y=0;y<N;y++)
            A[y]=atom[bitcount[x]+bitcount[y]][bitcount[x^F[y]]];
        for(int h=1;h<N;h*=2)for(int a=0;a<N;a+=2*h)
            for(int i=a;i<a+h;i++){
                U s=A[i],t=A[i+h];
                A[i]=s+((rtop*t+R-1)>>24);
                A[i+h]=t+((rtop*s+R-1)>>24);
            }
        z+=*max_element(A.begin(),A.end());
    }
    return z;
}
int main(){
    for(int j=0;j<10;j++){
        int x=labels[j];
        int y=(x&9)|((x&2)<<1)|((x&4)>>1);
        int t=find(labels,labels+10,y)-labels;
        assert(t<10);
        revv[j]=t;
    }
    for(int j=0;j<2048;j++)bitcount[j]=__builtin_popcount((unsigned)j);
    for(int k:{3,4})for(int i=0;i<(int)power(10,k);i++){
        U c,a,y;
        if(!(cin>>c>>a>>y)||max({c,a,y})>=E)return 2;
        auto &v=table[k][i];
        v.c=c;v.a=a;v.y=y;
        for(int l:{2,3})
            v.bad[l]=(power(c,l)+3*(power(a,l)+power(y,l))>=threshold(k*l,l));
        if(k==4)assert(!v.bad[3]);
    }
    if(!(cin>>rtop)||rtop>=R)return 2;
    for(auto &v:atom)for(U &a:v)if(!(cin>>a)||a>Y)return 2;
    for(int j=6;j<=11;j++)if(!(cin>>goal[j]))return 2;
    // Bound all additions/multiplications in exact_upper, including
    // the upward-rounding offset, before the first evaluation.
    W limit=Y;
    for(int j=0;j<11;j++) {
        assert(limit*rtop+R-1<power(2,64));
        limit+=(limit*rtop+R-1)/R;
    }
    assert(limit*2048<power(2,64));
    for(n=6;n<=11;n++){
        b=(n<9?2:3);
        required=threshold(n,b);
        for(int j=0;j<b;j++)motif[j]=(j<4*b-n?3:4);
        screened=relabelled=0;
        direct.clear();
        // AM-GM: an unresolved cycle must have a failing block in
        // its standard partition. Rotate to start with such a block.
        for(int k:{3,4}){
            if(find(motif,motif+b,k)==motif+b)continue;
            for(int i=0;i<(int)power(10,k);i++)if(table[k][i].bad[b]){
                int code=i;
                for(int j=k-1;j>=0;j--){word[j]=code%10;code/=10;}
                complete(k);
            }
        }
        cout<<"length "<<n<<" screened "<<screened<<" unresolved with multiplicity "
            <<relabelled<<" direct orbits "<<direct.size()<<flush;
        U best=0;
        for(U code:direct){
            U z=exact_upper(code);
            if(z>=goal[n]){
                cerr<<"unresolved cyclic code "<<code<<" z "<<z<<" goal "<<goal[n]<<endl;
                return 1;
            }
            best=max(best,z);
        }
        cout<<" max upper "<<best<<" strict cutoff "<<goal[n]<<endl;
    }
}
