// Exploratory search for *legal* depth-two counterexamples in strongly
// connected directed bipartite read graphs. No floating-point result here
// is a certificate. See check_scc.py for exact evaluation of winners.
// Build: c++ -O3 -march=native -std=c++17 scc.cpp -o scc
// Usage: ./scc A B seed restarts sweeps   (2<=B<=A<=2B, A,B<=13)
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <iomanip>
#include <numeric>
#include <random>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
constexpr int N=13;
constexpr double q=.452635694307432,r=.283617917258345,P=1+q*q+2*q*r*r;
static mt19937_64 gen;
static double table[4*N+1][4*N+1];
static U evals=0,changes=0,candidates=0;
static double uniform(){return (gen()>>11)*0x1p-53;}
static int rnd(int k){return int(gen()%k);}
static inline int wt(int i){return __builtin_popcount((unsigned)i);}
static inline int value(int t,int x){
    if(abs(t)==N+1) return t>0;
    return ((x>>(abs(t)-1))&1)^(t<0);
}
struct Tree{
    int root,left,right; unsigned support=0;
    Tree(int i,int a,int b):root(i),left(a),right(b){
        for(int j:{a,b}) if(abs(j)!=N+1) support|=1u<<(abs(j)-1);
        if(a!=b) support|=1u<<i;
    }
    int operator()(int x) const {return value((x>>root&1)?right:left,x);}
};
static vector<Tree> trees[N+1];
static void build(int n){
    auto &t=trees[n];
    if(!t.empty()) return;
    for(int s:{-1,1}) t.emplace_back(0,s*(N+1),s*(N+1));
    for(int j=0;j<n;j++) for(int s:{-1,1}) t.emplace_back(0,s*(j+1),s*(j+1));
    for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){
        for(int a:{-N-1,N+1,j+1,-j-1}) for(int b:{-N-1,N+1,j+1,-j-1})
            if(a!=b && (abs(a)<=N||abs(b)<=N)) t.emplace_back(i,a,b);
    }
    for(int i=0;i<n;i++) for(int j=0;j<n;j++) for(int k=0;k<n;k++)
        if(i!=j && i!=k && j!=k)
            for(int a:{j+1,-j-1}) for(int b:{k+1,-k-1}) t.emplace_back(i,a,b);
    assert(t.size()==size_t(2+2*n+5*n*(n-1)+4*n*(n-1)*(n-2)));
}
struct Moment{
    double t[N][N]={},s=0;
    void add(int y,double d){
        s+=d;
        for(unsigned p=y;p;p&=p-1){
            int i=__builtin_ctz(p);
            for(unsigned l=y;l;l&=l-1) t[i][__builtin_ctz(l)]+=d;
        }
    }
    double leaf(int i,int j,bool right) const {
        double all=(right?t[i][i]:s-t[i][i]);
        if(abs(j)==N+1) return j>0?all:0;
        int k=abs(j)-1;
        double ones=right?t[i][k]:t[k][k]-t[i][k];
        return j>0?ones:all-ones;
    }
    double sum(const Tree &a) const {return leaf(a.root,a.left,false)+leaf(a.root,a.right,true);}
};
struct Run {
    int A,B,V;
    vector<int> id,f,g;
    vector<int> best;
    double bestZ=-1;
    Run(int a,int b):A(a),B(b),V(a+b),id(V),f(1<<B),g(1<<A){}
    int dim(int i) const{return i<A?B:A;}
    int offset(int i) const{return i<A?A:0;}
    const Tree& tree(int i) const{return trees[dim(i)][id[i]];}
    void assign(int i,int h){
        id[i]=h;
        vector<int> &v=i<A?f:g;
        auto &t=tree(i);
        int j=i<A?i:i-A;
        for(int y=0;y<(int)v.size();y++) v[y]=(v[y]&~(1<<j))|(t(y)<<j);
    }
    void init(int style){
        for (int i=0;i<V;i++){
            int n=dim(i);
            int j=i<A?i:i-A;
            int a=j%B;
            int b=(a+1)%B;
            if(i>=A) b=(j+B<A)?j+B:b;
            int c=(style==2?0:rnd(n));
            unsigned mask=(1u<<a)|(1u<<b);
            if(style>=2 && (c!=a && c!=b)) mask|=1u<<c;
            vector<int> ok;
            for(int h=0;h<(int)trees[n].size();h++){
                const Tree &t=trees[n][h];
                if(t.support!=mask) continue;
                if(style==0 && (t(0)||!t(1<<a))) continue;
                if(style==1 && (t(0)||t(1<<a)||t(1<<b))) continue;
                if(style==2 && (t(0)||(wt(mask)==3 && t.root!=c))) continue;
                if(style==3 && t(0)) continue;
                ok.push_back(h);
            }
            assert(!ok.empty());
            assign(i,ok[rnd((int)ok.size())]);
        }
    }
    void reach(unsigned *s,int omit) const {
        for(int i=0;i<V;i++) s[i]=(i==omit?0u:tree(i).support<<offset(i))|(1u<<i);
        for(int j=0;j<V;j++)for(int i=0;i<V;i++) if(s[i]>>j&1u)s[i]|=s[j];
    }
    void check() const{
        unsigned s[2*N];
        reach(s,-1);
        for(int i=0;i<V;i++) assert(s[i]==(1u<<V)-1u);
    }
    double exact_float() const {
        double z=0;
        for (int y=0;y<(int)f.size();y++){
            double row=0;
            for(int x=0;x<(int)g.size();x++)
                row+=table[wt(x)+wt(y)][wt(x^f[y])+wt(y^g[x])];
            z+=row;
        }
        return z;
    }
    void record(double z){
        if(z>bestZ+1e-12){bestZ=z;best=id;}
    }
    double edit(int node,double temp,double oldZ){
        int n=dim(node),i=node<A?node:node-A;
        const auto &F=node<A?f:g;
        const auto &G=node<A?g:f;
        int bit=1<<i;
        double z0=0;
        Moment M;
        for(int y=0;y<(int)F.size();y++){
            int w=wt(y),fy=F[y]&~bit;
            double w0=0,w1=0;
            for(int l=0;l<(int)G.size();l+=2*bit)
                for(int x=l;x<l+bit;x++){
                    int j=wt(x^fy),k=w+wt(x);
                    w0+=table[k][j+wt(y^G[x])];
                    w1+=table[k+1][j+wt(y^G[x+bit])];
                }
            z0+=w0+r*w1;
            M.add(y,(1-r)*(w1-w0));
        }
        evals++;
        assert(abs(oldZ-(z0+M.sum(tree(node))))<1e-9);
        // Paths to 'node' still exist after removing its outgoing edges.
        // A replacement is admissible iff its support reaches all vertices.
        unsigned s[2*N];
        reach(s,node);
        unsigned all=(1u<<V)-1u;
        int off=offset(node);
        double high=-1e200;
        int arg=-1;
        auto &T=trees[n];
        for(int h=0;h<(int)T.size();h++){
            unsigned mask=1u<<node;
            for(unsigned v=T[h].support;v;v&=v-1) mask|=s[off+__builtin_ctz(v)];
            if(mask!=all)continue;
            candidates++;
            double score=M.sum(T[h]);
            if(temp>0) score-=temp*oldZ*log(-log(max(0x1p-53,uniform())));
            if(score>high){high=score;arg=h;}
        }
        assert(arg>=0);
        if(id[node]!=arg){assign(node,arg);changes++;}
        double z=z0+M.sum(tree(node));
        record(z);
        return z;
    }
    void run(int style,int sweeps){
        vector<int> order(V);
        iota(order.begin(),order.end(),0);
        init(style);
        check();
        double z=exact_float();
        record(z);
        for(int j=0;j<sweeps;j++){
            int warm=sweeps*2/3;
            double temp=j>=warm?0.:.043*exp(-4.4*j/max(1,warm-1));
            for(int k=V;k>1;k--) swap(order[k-1],order[rnd(k)]);
            U prev=changes;
            for(int i:order) z=edit(i,temp,z);
            check();
            if(temp==0 && changes==prev) break;
        }
        assert(abs(z-exact_float())<1e-9);
    }
    void emit(unsigned long long seed,int reps,int sweeps) {
        for(int i=0;i<V;i++) assign(i,best[i]);
        check();
        double z=exact_float();
        assert(abs(z-bestZ)<1e-9);
        cout<<A<<' '<<B<<' '<<seed<<' '<<reps<<' '<<sweeps<<' '<<evals<<' '<<changes<<' '<<candidates
            <<' '<<setprecision(15)<<z/pow(P,.5*V);
        for(int i=0;i<V;i++){
            const auto &t=tree(i);
            cout<<' '<<t.root<<','<<t.left<<','<<t.right;
        }
        cout<<endl;
    }
};
int main(int argc,char **argv){
    if(argc!=6)return 2;
    int A=stoi(argv[1]),B=stoi(argv[2]),reps=stoi(argv[4]),sweeps=stoi(argv[5]);
    U seed=stoull(argv[3]);
    if(B<2||A<B||A>2*B||A>N||reps<=0||sweeps<1)return 2;
    gen.seed(seed);build(A);build(B);
    for(int i=0;i<=4*N;i++)for(int j=0;j<=4*N;j++)
        table[i][j]=pow(q,i)*pow(r,j);
    Run run(A,B);
    for(int j=0;j<reps;j++) run.run(j%5,sweeps);
    run.emit(seed,reps,sweeps);
}
