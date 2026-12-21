// R304. Positive integer verification of the remaining three- and
// four-child tensor contractions. Requires C++17 and unsigned __int128.
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using L=uint64_t;
using W=unsigned __int128;
constexpr L E=10000000000ULL;
constexpr int N=22,H=2500,J=201;
constexpr int Q=N*N;
using Row=array<L,N>;
struct Pair{L a,b;};
struct Term{int j;L a,b;};
struct Branch{int rows,guesses;vector<Pair> x[2];};
struct Cover{vector<L> left,right;};
int m;
L priorA,priorB;
Row tt;
vector<Row> uni_lo,uni_hi;
vector<array<L,Q>> dbl_lo;
vector<Branch> all;

L input(L cap){
    L x=0;
    cin>>x;
    assert(cin && x<=cap);
    return x;
}
L up(W x,W y){
    assert(y>0 && y<(W(1)<<115));
    return (x+y-1)/y;
}
constexpr L cap=3*E;
Branch readbranch(int k){
    Branch b;
    assert(k==1 || k==2);
    b.rows=k==1 ? N:Q;
    b.guesses=1<<k;
    for(auto &v:b.x) {
        v.resize(b.rows*b.guesses);
        for(auto &p:v){p.a=input(cap);p.b=input(cap);}
    }
    return b;
}
Term next(const Branch &f,const Branch &g,int i,int j,int x,int y){
    W a=0,b=0;
    auto A=&f.x[x][i*f.guesses];
    auto B=&g.x[y][j*g.guesses];
    for(int u=0;u<f.guesses;++u)for(int v=0;v<g.guesses;++v){
        W t=W(A[u].a)*B[v].a*priorA;
        W w=W(A[u].b)*B[v].b*priorB;
        a=max(a,H*t+J*w);
        b=max(b,J*t+H*w);
    }
    L p=up(a,W(E)*E*H),q=up(b,W(E)*E*H);
    assert(p<=cap*16 && q<=cap*16);
    L s=p+q;
    auto k=1;
    for(;k<N && tt[k]*s<1000*q;++k){}
    assert(k<N && tt[k-1]*s<=1000*q);
    L d=tt[k]-tt[k-1];
    return {k-1,up(tt[k]*s-1000*q,d),up(1000*q-tt[k-1]*s,d)};
}
vector<L> factor(int n){
    int count=input(2000);
    assert(count>0);
    vector<W> vec(n,0);
    L mass=0;
    for(int k=0;k<count;++k){
        int l=input(n==N?m-1:m*m-1);
        L a=input(E);
        mass+=a;
        for(int i=0;i<n;++i)
            vec[i]+=W(a)*(n==N ? uni_lo[l][i] : dbl_lo[l][i]);
    }
    assert(mass<=9999980000ULL);
    vector<L> res;
    for(W x:vec)res.push_back(x/E);
    return res;
}
vector<Cover> getcover(int a,int b){
    int type=input(2);
    if(type==2)return {{factor(a),factor(b)}};
    assert(type==1);
    int count=input(2000);assert(count>0);
    L mass=0;
    vector<Cover> ls;
    for(int k=0;k<count;++k){
        int l=input(m*m-1);
        int r=input(b==N?m-1:m*m-1);
        L c=input(E);mass+=c;
        Cover v;
        for(int i=0;i<a;++i)v.left.push_back(W(c)*dbl_lo[l][i]/E);
        for(int j=0;j<b;++j)v.right.push_back(b==N ? uni_lo[r][j] : dbl_lo[r][j]);
        ls.push_back(v);
    }
    assert(mass<=9999970000ULL);
    return ls;
}
W cost(const array<Term,4>&row,const Row&v){
    W sum=0;
    for(const auto &t:row)sum+=W(t.a)*v[t.j]+W(t.b)*v[t.j+1];
    return sum;
}
int main(){
    ios_base::sync_with_stdio(false);cin.tie(nullptr);
    assert(W(9999980000ULL)*9999980000ULL<=W(E)*9999970000ULL);
    assert(E==input(E));
    m=input(256);assert(m);
    priorA=input(E);priorB=input(E);
    for(auto &a:tt)a=input(1000);
    for(int i=1;i<N;++i)assert(tt[i]>tt[i-1]);
    uni_lo.resize(m);uni_hi.resize(m);
    for(int j=0;j<m;++j)for(int i=0;i<N;++i){
        uni_lo[j][i]=input(cap);
        uni_hi[j][i]=input(cap);
    }
    dbl_lo.resize(m*m);
    for(int l=0;l<m*m;++l)
        for(int i=0;i<Q;++i)
            dbl_lo[l][i]=W(uni_lo[l/m][i/N])*uni_lo[l%m][i%N]/E;
    for(int i=0;i<22;++i)all.push_back(readbranch(i<10?1:2));
    L cases=0,checks=0;
    for(int k=0;k<198;++k){
        int f=input(21),g=input(21);assert(f>=10);
        const auto &A=all[f],&B=all[g];
        vector<vector<Cover>> ws;
        for(int v=0;v<m;++v)ws.push_back(getcover(A.rows,B.rows));
        vector<array<Term,4>> rows(B.rows);
        for(int i=0;i<A.rows;++i){
            for(int j=0;j<B.rows;++j)
                for(int x=0;x<4;++x)
                    rows[j][x]=next(A,B,i,j,x/2,x%2);
            for(int v=0;v<m;++v){
                auto &terms=ws[v];
                if(terms.size()==1){
                    L a=terms[0].left[i];
                    const auto &b=terms[0].right;
                    for(int j=0;j<B.rows;++j)
                        assert(cost(rows[j],uni_hi[v])<=W(a)*b[j]);
                }else{
                    for(int j=0;j<B.rows;++j){
                        W bound=0;
                        for(const auto &w:terms)bound+=W(w.left[i])*w.right[j];
                        assert(cost(rows[j],uni_hi[v])<=bound);
                    }
                }
            }
        }
        ++cases;
        checks+=L(m)*A.rows*B.rows;
    }
    cout<<"mixed operations "<<cases<<", pointwise checks "<<checks<<"\nPASS\n";
}
