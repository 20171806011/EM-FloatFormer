// Independent m=5 certificate, C++17. See five.py for parameters and proof.
// The first filter multiplies r-bounds via an adaptive reduction tree
// with upper rounding. Only exact integer arithmetic is used.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

using namespace std;
using U = uint64_t;
constexpr int D=352, M=5, N=32, K=120;
using Mask=bitset<D>;
using Pref=array<int,M>;
struct alignas(64) Row { uint16_t a[N]; };
static Row T[M+1][N];
static int wt[N];
static unsigned U16;
static U V[11][11], goalV, goalT;
static uint32_t tt[D];
static int perm[K][D], invperm[K][D];
static Mask ge[K][D], canon[K], tail[D];
static U visits=0, covered=0, pass=0, finalists=0, prefix=0;

static inline Row phi(const Row& a, const Row& b) {
    Row c;
    for (int i=0; i<N; i++) {
        unsigned l = min(a.a[i],b.a[i]), h=max(a.a[i],b.a[i]);
        c.a[i]=h+1+(l*U16 >>16);
    }
    return c;
}

static inline U top(const int (&F)[N]) {
    Row t[N];
    for(int y=0;y<N;y++) t[y]=T[wt[y]][F[y]];
    for(int h=N/2;h;h/=2)
        for(int y=0;y<h;y++) t[y]=phi(t[y],t[y+h]);
    U s=0;
    for(int x=0;x<N;x++) s+=t[0].a[x];
    return s;
}

static inline U direct(const int (&F)[N]) {
    U z=0;
    for(int x=0;x<N;x++){
        U a[N]={};
        for(int y=0;y<N;y++){
            const auto & W=V[wt[x]+wt[y]];
            const int i=wt[x^F[y]];
            for(int g=0;g<N;g++) a[g]+=W[i+wt[y^g]];
        }
        z+=*max_element(a,a+N);
    }
    return z;
}

static void extend(Pref p, int d) {
    Mask allowed;
    if(d==0) allowed.set();
    else allowed=tail[p[d-1]];
    int fix[D]={};
    for(int k=0;k<K;k++){
        Pref a{};
        for(int i=0;i<d;i++) {
            int x=perm[k][p[i]], j=i;
            while(j>0 && a[j-1]>x) { a[j]=a[j-1]; --j; }
            a[j]=x;
        }
        int j=0;
        while(j<d && a[j]==p[j]) ++j;
        if(j==d){
            allowed &=canon[k];
            if(d==M-1)
                for(int t=p[d-1];t<D;t++)
                    if(perm[k][t]==t) fix[t]++;
        } else {
            assert(a[j]>p[j]); // p is a canonical prefix
            allowed &=ge[k][p[j]];
            int t=invperm[k][p[j]];
            if(allowed[t]) {
                int i=j;
                while(i<d-1 && a[i]==p[i+1]) ++i;
                int s=(i<d-1?p[i+1]:t);
                if(a[i]<s) allowed.reset(t);
                else if(a[i]==s && d==M-1) fix[t]++;
            }
        }
    }
    if (d<M-1) {
        for(int t=(d?p[d-1]:0);t<D;t++) if(allowed[t]) {
            p[d]=t;
            extend(p,d+1);
        }
        return;
    }
    prefix++;
    int low[N];
    for(int y=0;y<N;y++){
        int code=0;
        for(int j=0;j<d;j++) code|=((tt[p[j]]>>y)&1u)<<j;
        low[y]=code;
    }
    for(int t=p[d-1];t<D;t++) if (allowed[t]) {
        assert(fix[t]>=1 && K%fix[t]==0);
        ++visits;
        covered+=K/fix[t];
        int F[N];
        for(int y=0;y<N;y++) F[y]=low[y]|(((tt[t]>>y)&1u)<<d);
        if(top(F)<goalT) continue;
        pass++;
        U z=direct(F);
        if(z<goalV) continue;
        ++finalists;
        cout<<"candidate";
        p[d]=t;
        for(int j:p) cout<<' '<<j;
        cout<<' '<<z<<'\n';
    }
}

int main() {
    for(int x=0;x<N;x++) wt[x]=__builtin_popcount((unsigned)x);
    if(!(cin>>U16>>goalT>>goalV) || U16>18600) return 2;
    for(auto &v:T) for(auto &row:v) for(auto &a:row.a)
        if(!(cin>>a) || a>16000) return 2;
    // Even if all inputs are equal to 16000, phi^5 is below 56000.
    for(auto &v:V) for(auto &a:v) if(!(cin>>a) || a>1000000000000000ULL) return 2;
    for(auto &v:tt) if(!(cin>>v)) return 2;
    for(int t=0;t<D;t++) for(int j=t;j<D;j++) tail[t].set(j);
    for(int k=0;k<K;k++){
        for(int t=0;t<D;t++){
            int j;
            if(!(cin>>j)||j<0||j>=D) return 2;
            perm[k][t]=j; invperm[k][j]=t;
            if(j>=t) canon[k].set(t);
        }
        Mask b;
        for(int j=D-1;j>=0;j--){
            int t=invperm[k][j];
            assert(perm[k][t]==j);
            b.set(t);
            ge[k][j]=b;
        }
    }
    extend(Pref{},0);
    cout<<"total "<<prefix<<' '<<visits<<' '<<covered<<' '<<pass<<' '<<finalists<<endl;
}
