// R304. Nonadaptive forward forest. Independent integer check of the
// tensor inequalities in fan.md. Compile C++17 with assertions enabled.
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <vector>
using namespace std;
using I = uint64_t;
using W = unsigned __int128;
constexpr int MAXD=8, MAXN=32;
constexpr I S=I(1)<<48, L=10000000;
constexpr I D=1000000000000, Q=452635694309, R=283617917259, H=1130353178578;
constexpr I B=2500, J=201, det=B*B-J*J;
constexpr int F[]={1,2,4,6,7,8,9,11,13,14};
constexpr I slack=S>>25, excess=S>>31;
using Ray=array<I,MAXN>;
struct Vec { I x,y; };
struct Opt { Vec v[2]; int n; };
struct Step { Opt x[2]; };
static int n;
static Ray ts;
static Step gate[16][MAXN], unary[3];
static I root[3][MAXN];
static I q,r,h,c;
static I up(W a, I b) {
    assert(b>0 && a<W(64*S)*b);
    return I((a+b-1)/b);
}
static inline I mul(I a,I b) {
    assert(a<=64*S && b<=64*S);
    W z=(W(a)*b+S-1)>>48;
    assert(z<=64*S);
    return I(z);
}
static inline I down(I a,I b) {
    assert(a<=64*S && b<=64*S);
    W z=W(a)*b>>48;
    assert(z<=64*S);
    return I(z);
}
static inline I both(Vec a,Vec b){return mul(a.x,b.x)+mul(a.y,b.y);}
static inline Vec combine(Vec a, Vec b){return {mul(a.x,b.x),mul(a.y,b.y)};}
static inline bool le(Vec a, Vec b){return a.x<=b.x && a.y<=b.y;}
static I guess(Vec x) {return max(x.x+mul(r,x.y),x.y+mul(r,x.x));}
static I one(int f,int x,int y){return mul(mul(x?q:S,h),(x^((f>>y)&1))?r:S);}
extern "C" void fan_init(int N,const I *t) {
    // The outer rectangle is scaled by 10^15 in the R304 root proof.
    assert(Q*1000>=452635694308432 && R*1000>=283617917258445);
    // Use the slightly wider interval (Q-3,R-2) / 10^12 below.
    assert((Q-3)*1000<=452635694306432 && (R-2)*1000<=283617917258245);
    assert(W(H)*H*D < W(D)*D*D+W(Q-3)*(Q-3)*D+2*W(Q-3)*(R-2)*(R-2));
    assert(W(J)*D*D<W(B)*R*R && R<D && Q<D);
    n=N; assert(2<=n && n<=MAXN);
    q=up(W(Q)*S,D);r=up(W(R)*S,D);h=up(W(D)*S,H);c=up(W(J)*S,B);
    for(int j=1;j<=2;j++)for(int x=0;x<2;x++)
        unary[j].x[x]={{{one(j,x,0),one(j,x,1)},{0,0}},1};
    for(int i=0;i<n;i++){
        ts[i]=t[i];assert(0<t[i]&&t[i]<L&&(!i||t[i-1]<t[i]));
        I a=L-t[i],b=t[i];
        assert(a*B>b*J && b*B>a*J);
        Vec raw={up(W(a*B-b*J)*B*S,L*det),up(W(b*B-a*J)*B*S,L*det)};
        root[0][i]=guess(raw);
        for(int j=1;j<=2;j++){
            root[j][i]=0;
            for(int x=0;x<2;x++)root[j][i]+=guess(combine(raw,unary[j].x[x].v[0]));
        }
        for(int f:F)for(int x=0;x<2;x++){
            Opt &z=gate[f][i].x[x];z.n=2;
            for(int g=0;g<2;g++){
                Vec m={mul(raw.x,g?r:S),mul(raw.y,g?S:r)};
                z.v[g]={both(m,{one(f,x,0),one(f,x,2)}),both(m,{one(f,x,1),one(f,x,3)})};
            }
            if(le(z.v[0],z.v[1])){z.v[0]=z.v[1];z.n=1;}
            else if(le(z.v[1],z.v[0])) z.n=1;
        }
    }
}
extern "C" void fan_root(I *w) {
    for(int j=0;j<3;j++)for(int i=0;i<n;i++)w[j*n+i]=root[j][i];
}
static void project(Vec a,Ray &w){
    I s=a.x+a.y;
    assert(0<s && s<=64*S);
    W t=W(a.y)*L;
    int j=1;
    while(j<n && W(s)*ts[j]<t)j++;
    assert(j<n && W(s)*ts[j-1]<=t);
    I g=ts[j]-ts[j-1];
    w[j-1]+=up(W(s)*ts[j]-t,g);
    w[j]+=up(t-W(s)*ts[j-1],g);
    assert(w[j-1]<=64*S && w[j]<=64*S);
}
static void walk(const Step **op,int d,const Vec *v,int count,Ray &w){
    if(!d){
        Vec z{};
        for(int i=0;i<count;i++){
            z.x=max(z.x,v[i].x+mul(c,v[i].y));
            z.y=max(z.y,v[i].y+mul(c,v[i].x));
        }
        project(z,w);return;
    }
    Vec b[1<<MAXD];
    for(const auto &l:op[0]->x){
        int j=0;
        for(int t=0;t<l.n;t++)for(int i=0;i<count;i++)b[j++]=combine(v[i],l.v[t]);
        walk(op+1,d-1,b,j,w);
    }
}
static size_t rows(int k){size_t m=1;for(int i=0;i<k;i++)m*=n;return m;}
static Ray build(int k,const int *fs,int neg,int pos,size_t id){
    assert(k>=0 && neg>=0 && pos>=0 && k+neg+pos<=MAXD);
    const Step *op[MAXD];int j=k;
    while(j){j--;op[j]=&gate[fs[j]][id%n];id/=n;}
    for(int t=0;t<neg;t++)op[k+t]=&unary[1];
    for(int t=0;t<pos;t++)op[k+neg+t]=&unary[2];
    Ray w{};Vec base={h,mul(h,q)};
    walk(op,k+neg+pos,&base,1,w);return w;
}
extern "C" void fan_table(int k,const int *fs,int neg,int pos,I *out){
    for(size_t i=0;i<rows(k);i++){
        Ray w=build(k,fs,neg,pos,i);
        for(int j=0;j<n;j++)*out++=w[j];
    }
}

#ifndef FAN_SHARED
static vector<Ray> U;
static int deg,m;
static size_t words[MAXD+1],states[MAXD+1],mixed;
static Ray readmix(istream &in){
    int a;assert(in>>a);assert(-m<=a && a<m);
    if(a>=0)return U[a];
    mixed++;
    I total=0; Ray v{};
    for(int j=0;j<-a;j++){
        int b;I w;assert(in>>b>>w);
        assert(0<=b && b<m && w<=S);
        total+=w;assert(total<=S);
        for(int i=0;i<n;i++)v[i]+=down(U[b][i],w);
    }
    return v;
}
static W mass(const Ray &w,const Ray &u){
    W a=0;
    for(int i=0;i<n;i++)a+=W(w[i])*u[i];
    return a;
}
static void local(istream &in,int k,int *fs,int neg,int pos) {
    vector<Ray> factors(m*k);
    for(auto &row:factors)row=readmix(in);
    size_t count=rows(k);
    words[k]++;states[k]+=count;
    for(size_t id=0;id<count;id++){
        Ray w=build(k,fs,neg,pos,id);
        size_t z=id;int a[MAXD];
        for(int j=k-1;j>=0;j--){a[j]=z%n;z/=n;}
        for(int l=0;l<m;l++){
            I right=k?S-slack:S+excess;
            for(int i=0;i<k;i++)right=down(right,factors[l*k+i][a[i]]);
            if(mass(w,U[l])>W(right)*S){
                cerr<<"Failed k="<<k<<" word="<<words[k]<<" id="<<id<<" test="<<l<<"\n";
                abort();
            }
        }
    }
}
static void enumerate(istream &in,int k,int *fs,int j=0,int start=0){
    if(j<k) {
        for(int a=start;a<10;a++){
            fs[j]=F[a];enumerate(in,k,fs,j+1,a);
        }
    } else {
        for(int l=0;l<deg-k;l++)for(int neg=l;neg>=0;neg--)local(in,k,fs,neg,l-neg);
    }
}
static void stars(){
    int count=0;
    for(int len=0;len<=deg;len++)for(int neg=0;neg<=len;neg++){
        if(len==1&&neg==0)continue;
        I total=0;
        for(int mask=0;mask<(1<<len);mask++){
            Vec z={h,mul(h,q)};
            for(int j=0;j<len;j++)z=combine(z,unary[j<neg?1:2].x[mask>>j&1].v[0]);
            I a=guess(z);
            assert(a<64*S);total+=a;
            assert(total<S);
        }
        count++;
    }
    cout<<"Strict unary-only stars "<<count<<". The single copy is handled by P.\n";
}
int main(int argc,char **argv){
    assert(argc==2);
    ifstream in(argv[1]);assert(in>>deg>>n>>m);
    assert(deg>=2 && deg<=MAXD && 2<=n && n<=9 && 3<=m && m<=150);
    Ray grid{};
    for(int j=0;j<n;j++)assert(in>>grid[j]);
    fan_init(n,grid.data());
    U.resize(m);
    for(int j=0;j<m;j++)for(int i=0;i<n;i++){
        I y;assert(in>>y);assert(0<y && y<=S+S/4);
        if(j<3)assert(y>=root[j][i]);
        U[j][i]=y;
    }
    I norm=S-slack;
    for(int i=0;i<deg;i++)norm=mul(norm,S+excess);
    assert(norm<S);
    stars();
    int fs[MAXD];
    for(int k=0;k<deg;k++){
        enumerate(in,k,fs);
        cout<<"k="<<k<<" local rules "<<words[k]<<" ray tuples "<<states[k]<<" checks "<<states[k]*m<<endl;
    }
    string rest;assert(!(in>>rest));assert(in.eof());
    cout<<"Verified forest input degree <= "<<deg<<", "<<n<<" rays, "<<m<<" potentials, "<<mixed<<" mixed factors.\n";
}
#endif

