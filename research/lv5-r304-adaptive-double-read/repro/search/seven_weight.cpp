// Independent R304 7+7 certificate. C++17 and exact integer arithmetic.
// Use seven.py, which computes the input and checks the resulting census.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#if defined(__AVX512BW__)
#include <immintrin.h>
using Vec=__m512i;
static inline Vec get(const uint16_t*a){return _mm512_load_si512(a);}
static inline void put(uint16_t*a,Vec x){_mm512_store_si512(a,x);}
static inline Vec calc(Vec x,unsigned c){
    return _mm512_add_epi16(_mm512_set1_epi16(1),_mm512_mulhi_epu16(x,_mm512_set1_epi16((short)c)));
}
static inline Vec plusv(Vec a,Vec b){return _mm512_add_epi16(a,b);}
static inline Vec smaller(Vec a,Vec b){return _mm512_min_epu16(a,b);}
static inline Vec larger(Vec a,Vec b){return _mm512_max_epu16(a,b);}
#endif
using namespace std;
using U=uint64_t;
constexpr int M=7,N=128,D=533,K=5040;
using Mask=bitset<D>;
using Pref=array<int,M>;
template<int n> struct alignas(n*2) Row { uint16_t a[n]; };
template<int n> using Table=Row<n>[M+1][n];
static Table<16> T4;
static Table<32> T5;
static Table<64> T6;
static Row<64> zero[4];
static unsigned excess[15];
static Table<128> T7;
static int wt[N];
static unsigned R,Q,RQ,Rfine,chord[3][2];
static U V[15][15],target[7],tt[D][2];
static unsigned WX[N];
static int perm[K][D], invperm[K][D];
static Mask ge[K][D],canon[K],tail[D];
static unsigned parts,part;
static U p3=0,p4=0,cover4=0,f4=0,p5=0,f5=0,d5=0,p6=0,f6=0,p7=0,f7=0,hits=0;

static inline unsigned mul(unsigned x,unsigned c) {return 1+((x*c)>>16);}
template<int n> static inline Row<n> phi(const Row<n>& a,const Row<n>&b) {
    Row<n> z;
    #if defined(__AVX512BW__)
    if constexpr(n%32==0){
        for(int i=0;i<n;i+=32){
            Vec x=get(a.a+i),y=get(b.a+i);
            put(z.a+i,plusv(larger(x,y),calc(smaller(x,y),R)));
        }
        return z;
    }
    #endif
    for(int i=0;i<n;i++){
        unsigned lo=min(a.a[i],b.a[i]),hi=max(a.a[i],b.a[i]);
        z.a[i]=hi+mul(lo,R);
    }
    return z;
}
template<int n> static inline U top(const int (&F)[N],const Table<n>&T){
    Row<n> t[N];
    for(int y=0;y<N;y++)t[y]=T[wt[y]][F[y]];
    for(int h=N/2;h;h/=2)
        for(int y=0;y<h;y++)t[y]=phi(t[y],t[y+h]);
    U s=0;
    for(int x=0;x<n;x++)s+=U(WX[x])*t[0].a[x];
    return s;
}
using J=Row<64>;
static inline J paired(const J &a,const J& b,
                       const J& c,const J& d,const J&e,const J&f,unsigned rate){
    J z;
    #if defined(__AVX512BW__)
    for(int i=0;i<64;i+=32){
        Vec x=get(a.a+i),y=get(b.a+i);
        Vec same=plusv(larger(x,y),calc(smaller(x,y),R));
        Vec l=plusv(get(c.a+i),calc(get(f.a+i),rate));
        Vec r=plusv(get(d.a+i),calc(get(e.a+i),rate));
        put(z.a+i,larger(same,larger(l,r)));
    }
    return z;
    #endif
    for(int i=0;i<64;i++){
        unsigned lo=min(a.a[i],b.a[i]),hi=max(a.a[i],b.a[i]);
        unsigned same=hi+mul(lo,R);
        unsigned opp1=c.a[i]+mul(f.a[i],rate);
        unsigned opp2=d.a[i]+mul(e.a[i],rate);
        z.a[i]=max(same,max(opp1,opp2));
    }
    return z;
}
static inline J inflated(const J&u,unsigned c){
    J z;
    #if defined(__AVX512BW__)
    for(int i=0;i<64;i+=32){
        Vec x=get(u.a+i);
        put(z.a+i,plusv(x,calc(x,c)));
    }
    #else
    for(int i=0;i<64;i++)z.a[i]=u.a[i]+mul(u.a[i],c);
    #endif
    return z;
}
static inline U lastgate(const int (&F)[N]){
    // A state j outside [-l,l-1] at subtree height l has a fixed
    // preferred label for every leaf, so state(j) times phi suffices.
    J base[N];
    J t[2][15][N];
    for(int y=0;y<N;y++)base[y]=T6[wt[y]][F[y]];
    for(int j=5;j<=8;j++){
        t[0][j][0]=zero[j-5];
        for(int y=1;y<N;y++)t[0][j][y]=inflated(base[y],excess[j]);
    }
    for(int l=1;l<=M;l++){
        int h=N>>l;
        auto &src=t[(l-1)&1],&dst=t[l&1];
        int low=max(-l,l-M),high=min(l-1,M-l);
        for(int e=low;e<=high;e++){
            int j=e+7;
            int u=e>=0? j+1:j-1;
            int v=e>=0? j-1:j+1;
            unsigned rate=e==0?Q:(e==-1?RQ:R);
            for(int y=0;y<h;y++){
                dst[j][y]=paired(src[j][y],src[j][y+h],src[u][y],src[u][y+h],
                                 src[v][y],src[v][y+h],rate);
            }
        }
        if(l>=4)continue; // no more outside states after this point
        for(int y=0;y<h;y++)base[y]=phi(base[y],base[y+h]);
        int first=max(-l-1,l+1-M)-1,last=min(l,M-l-1)+1;
        for(int e=first;e<=last;e++)if(e<low||e>high)
            for(int y=0;y<h;y++)dst[e+7][y]=inflated(base[y],excess[e+7]);
    }
    U z=0;
    for(int x=0;x<64;x++)z+=U(WX[x])*t[1][7][0].a[x];
    return z;
}
template<int n> static inline Row<n> psi(const Row<n> &a,const Row<n> &b) {
    Row<n> z;
    #if defined(__AVX512BW__)
    if constexpr(n%32==0){
        for(int i=0;i<n;i+=32){
            Vec x=get(a.a+i),y=get(b.a+i);
            Vec lo=smaller(x,y),hi=larger(x,y);
            Vec best=plusv(hi,calc(lo,R));
            for(int k=0;k<3;k++)
                best=larger(best,plusv(calc(hi,chord[k][0]),calc(lo,chord[k][1])));
            put(z.a+i,best);
        }
        return z;
    }
    #endif
    for(int i=0;i<n;i++){
        unsigned lo=min(a.a[i],b.a[i]),hi=max(a.a[i],b.a[i]);
        unsigned best=hi+mul(lo,R);
        for(int k=0;k<3;k++){
            unsigned x=mul(hi,chord[k][0])+mul(lo,chord[k][1]);
            best=max(best,x);
        }
        z.a[i]=best;
    }
    return z;
}
template<int n> static inline U hull(const int (&F)[N],const Table<n>&T){
    Row<n> t[N];
    for(int y=0;y<N;y++)t[y]=T[wt[y]][F[y]];
    for(int h=N/2;h;h/=2)
        for(int y=0;y<h;y++)t[y]=psi(t[y],t[y+h]);
    U s=0;
    for(int x=0;x<n;x++)s+=U(WX[x])*t[0].a[x];
    return s;
}

static unsigned R32;
using RVec=array<uint32_t,N>;
static RVec Val[M+1][N];
// Coarser upper bound on the exact simultaneous reverse response.
static inline U direct32(const int (&F)[N]){
    alignas(64) RVec z[N];
    for(int y=0;y<N;y++)z[y]=Val[wt[y]][F[y]];
    for(int h=1;h<N;h*=2)for(int j=0;j<N;j+=2*h)for(int t=j;t<j+h;t++){
        for(int x=0;x<N;x++){
            unsigned u=z[t][x],v=z[t+h][x];
            z[t][x]=u+1+((v*R32)>>11);
            z[t+h][x]=v+1+((u*R32)>>11);
        }
    }
    for(int g=1;g<N;g++)for(int x=0;x<N;x++)z[0][x]=max(z[0][x],z[g][x]);
    U s=0;
    for(int x=0;x<N;x++)s+=z[0][x];
    return s;
}

static inline U fine(U a) {return 1+((a*Rfine)>>24);}
static U direct(const int (&F)[N]){
    U z=0;
    for(int x=0;x<N;x++){
        U a[N];
        for(int y=0;y<N;y++)a[y]=V[wt[x]+wt[y]][wt[x^F[y]]];
        for(int h=1;h<N;h*=2)for(int j=0;j<N;j+=2*h)for(int t=j;t<j+h;t++){
            U u=a[t],v=a[t+h];
            a[t]=u+fine(v);
            a[t+h]=v+fine(u);
        }
        z+=*max_element(a,a+N);
    }
    return z;
}
static inline int bit(int j,int y){return int((tt[j][y>>6]>>(y&63))&1);}

#include <map>
#include <vector>
// Each node belongs to a fixed set of y assignments. For the contemplated
// final gate t it only uses the truth table restricted to that set.
// Equal child pairs have equal values in any one evaluation of the DAG.
constexpr int MaxDAG=5000;
struct Node{int l,r,largest;};
static Node graph[MaxDAG];
static int root[D],count_nodes=2*N;
static int beginlevel[M+1],endlevel[M+1];
static void init_dag(){
    int v[N][D];
    for(int y=0;y<N;y++)for(int t=0;t<D;t++)v[y][t]=2*y+bit(t,y);
    for(int k=1;k<=M;k++){
        beginlevel[k]=count_nodes;
        int h=N>>k;
        map<pair<int,int>,int> dict;
        for(int t=D-1;t>=0;t--){
            for(int y=0;y<h;y++){
                int l=v[y][t],r=v[y+h][t];
                auto e=dict.emplace(make_pair(l,r),count_nodes);
                if(e.second){
                    assert(count_nodes<MaxDAG);
                    graph[count_nodes++]={l,r,t};
                }
                v[y][t]=e.first->second;
            }
        }
        endlevel[k]=count_nodes;
    }
    for(int t=0;t<D;t++){
        root[t]=v[0][t];
        assert(graph[root[t]].largest==t);
    }
}
template<int n,bool last> static inline void dag(int first,const int(&A)[N],const Table<n>&T,
                                                Row<n>(&work)[MaxDAG],U(&scores)[D]){
    for(int y=0;y<N;y++){
        work[2*y]=T[wt[y]][A[y]];
        work[2*y+1]=T[wt[y]][A[y]+n/2];
    }
    for(int k=1;k<=M;k++){
        for(int i=beginlevel[k];i<endlevel[k];i++){
            auto z=graph[i];
            if(z.largest<first)break;
            if constexpr(last)work[i]=phi(work[z.l],work[z.r]);
            else work[i]=psi(work[z.l],work[z.r]);
        }
    }
    for(int t=first;t<D;t++){
        U sum=0;
        const auto &row=work[root[t]];
        for(int x=0;x<n;x++)sum+=U(WX[x])*row.a[x];
        scores[t]=sum;
    }
}
static Row<32> w5[MaxDAG];
static Row<64> w6[MaxDAG];
static Row<128> w7[MaxDAG];
static void eval4(Pref p) {
    int A[N],B[N],C[N],Z[N];
    U s5[D],s6[D],s7[D];
    for(int y=0;y<N;y++){
        int v=0;
        for(int j=0;j<4;j++)v|=bit(p[j],y)<<j;
        A[y]=v;
    }
    if(hull(A,T4)<target[0])return;
    ++f4;
    dag<32,false>(p[3],A,T5,w5,s5);
    for(int a=p[3];a<D;a++){
        ++p5;
        if(s5[a]<target[1])continue;
        ++f5;
        for(int y=0;y<N;y++)B[y]=A[y]|(bit(a,y)<<4);
        dag<64,false>(a,B,T6,w6,s6);
        for(int b=a;b<D;b++){
            ++p6;
            if(s6[b]<target[2])continue;
            ++f6;
            for(int y=0;y<N;y++)C[y]=B[y]|(bit(b,y)<<5);
            if(D-b>25 && lastgate(C)<target[3])continue;
            ++d5;
            dag<128,true>(b,C,T7,w7,s7);
            for(int d=b;d<D;d++){
                ++p7;
                if(s7[d]<target[4])continue;
                ++f7;
                for(int y=0;y<N;y++)Z[y]=C[y]|(bit(d,y)<<6);
                if(direct32(Z)<target[6])continue;
                U z=direct(Z);
                if(z<target[5])continue;
                ++hits;
                cout<<"candidate";
                for(int i=0;i<4;i++)cout<<' '<<p[i];
                cout<<' '<<a<<' '<<b<<' '<<d<<' '<<z<<'\n';
            }
        }
    }
}
static void enumerate(Pref p,int d){
    if(d==3 && (p3++%parts)!=part)return;
    Mask allowed;
    if(!d)allowed.set();else allowed=tail[p[d-1]];
    int fix[D]={};
    for(int k=0;k<K;k++){
        Pref a{};
        for(int i=0;i<d;i++){
            int x=perm[k][p[i]],j=i;
            while(j>0&&a[j-1]>x){a[j]=a[j-1];--j;}
            a[j]=x;
        }
        int j=0;while(j<d&&a[j]==p[j])++j;
        if(j==d){
            allowed&=canon[k];
            if(d==3)for(int t=p[2];t<D;t++)if(perm[k][t]==t)++fix[t];
        }else{
            assert(a[j]>p[j]);
            allowed&=ge[k][p[j]];
            int t=invperm[k][p[j]];
            if(allowed[t]){
                int i=j;while(i<d-1&&a[i]==p[i+1])++i;
                int s=i<d-1?p[i+1]:t;
                if(a[i]<s)allowed.reset(t);
                else if(a[i]==s&&d==3)++fix[t];
            }
        }
    }
    for(int t=(d?p[d-1]:0);t<D;t++)if(allowed[t]){
        p[d]=t;
        if(d!=3)enumerate(p,d+1);
        else{
            assert(fix[t]>0&&K%fix[t]==0);
            ++p4;cover4+=K/fix[t];
            eval4(p);
        }
    }
}
template<int n> static void readtab(Table<n>&T){
    for(auto &h:T)for(auto &r:h)for(auto &v:r.a)cin>>v;
}
int main(){
    ios_base::sync_with_stdio(false);cin.tie(nullptr);
    for(int x=0;x<N;x++)wt[x]=__builtin_popcount((unsigned)x);
    if(!(cin>>part>>parts>>R>>Q>>RQ)||part>=parts)return 2;
    cin>>Rfine>>R32;
    for(auto &a:WX)cin>>a;
    for(auto &u:Val)for(auto &v:u)for(auto &a:v)cin>>a;
    for(auto &v:chord)for(auto &c:v)cin>>c;
    for(auto &a:target)cin>>a;
    readtab(T4);readtab(T5);readtab(T6);readtab(T7);
    for(auto &z:zero)for(auto &v:z.a)cin>>v;
    for(auto &e:excess)cin>>e;
    for(auto &v:V)for(auto &a:v)cin>>a;
    for(auto &v:tt)cin>>v[0]>>v[1];
    for(int t=0;t<D;t++)for(int j=t;j<D;j++)tail[t].set(j);
    for(int k=0;k<K;k++){
        for(int t=0;t<D;t++){
            int j;if(!(cin>>j)||j<0||j>=D)return 2;
            perm[k][t]=j;invperm[k][j]=t;
            if(j>=t)canon[k].set(t);
        }
        Mask b;
        for(int j=D-1;j>=0;j--){
            int t=invperm[k][j];assert(perm[k][t]==j);
            b.set(t);ge[k][j]=b;
        }
    }
    init_dag();
    enumerate(Pref{},0);
    cout<<"total "<<part<<' '<<parts<<' '<<p3<<' '<<p4<<' '<<cover4<<' '<<f4
        <<' '<<p5<<' '<<f5<<' '<<p6<<' '<<f6<<' '<<d5<<' '<<p7<<' '<<f7<<' '<<hits<<endl;
}
