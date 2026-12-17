// Two-round exhaustive certificate. C++17, integers only.
// Compile with: c++ -std=c++17 -O3 two_round.cpp -o two_round
// Independent of frontier.py. Bit 0 is the first coordinate.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
using Vec=array<int,8>;
using Perm=array<int,3>;
int bit(int x) {return __builtin_parity((unsigned)x);}
int shear(int x) {return x ^ ((x&1)<<2);}
int image(int s) {
    int t=0;
    for(int x=0;x<8;++x) if((s>>x)&1) t|=1<<shear(x);
    return t;
}
Vec ind(int s) {
    Vec r{};
    for(int x=0;x<8;++x)r[x]=(s>>x)&1;
    return r;
}
Vec plusv(Vec a,const Vec& b) {
    for(int i=0;i<8;++i)a[i]+=b[i];
    return a;
}
Vec fwht(Vec v) {
    for(int h=1;h<8;h*=2)
        for(int i=0;i<8;i+=2*h)
            for(int j=i;j<i+h;++j) {
                int s=v[j]+v[j+h], d=v[j]-v[j+h];
                v[j]=s;v[j+h]=d;
            }
    return v;
}
// Input nonnegative integer mass by latent. Output in units 1/1024
// when the combined mass of both labels equals 1 at each state.
int score_spectrum(Vec a) {
    for(int &x:a)x=abs(x);
    int s=64*a[0];
    for(int q=0;q<8;++q) {
        int common=max(4*a[q],3*max(a[q^1],a[q^2]));
        s-=max(common,3*a[q^4])+max(common,3*a[q^5]);
    }
    return s;
}
int terminal(const Vec& a,int base) {
    Vec c=fwht(a), d=c;
    // For q != 0 the other label has the negative transform.
    // Only magnitudes enter the loss.
    d[0]=8*base-c[0];
    return score_spectrum(c)+score_spectrum(d);
}
int direct_loss(const Vec& v) {
    int z=0;
    for(int g=0;g<2;++g) for(int q=0;q<8;++q) {
        int mn=1000000000;
        for(int i=0;i<3;++i) {
            int err[2][2]={};
            for(int x=0;x<8;++x) {
                int now=g?shear(x):x, target=bit(q&now), truth=(now>>i)&1;
                err[truth][target]+=7*v[x];
                err[1-truth][target]+=v[x];
            }
            mn=min(mn,min(err[0][0],err[0][1])+min(err[1][0],err[1][1]));
        }
        z+=mn;
    }
    return z;
}
// Four maps of a binary receipt to the next binary label.
int map8(int i,int fn,int x) {
    const int s=(x>>i)&1;
    return ((fn>>s)&1)*7 + ((fn>>(1-s))&1);
}
vector<Vec> free_updates(int s) {
    set<Vec> opts;
    for(int i=0;i<3;++i)for(int f=0;f<4;++f) {
        Vec v{};
        for(int x=0;x<8;++x)if((s>>x)&1)v[x]=map8(i,f,x);
        opts.insert(v);
    }
    return vector<Vec>(opts.begin(),opts.end());
}
// For an optimal affine-plane start, enumerate all relevant simultaneous
// current-optimal actions. After fixing any round-2 decoder, the value
// of each update at this cell does not depend on q or the fair mask.
// It fixes a best map per coordinate, and a ranking of the coordinates.
// 0 = unrestricted, 1 = skip irreducibly fair rows, 2 = ban the
// low coordinate there but permit either of the other coordinates.
int intervention=0;
vector<Vec> affine_updates(int s) {
    int loss[8][3]={};
    for(int q=0;q<8;++q)for(int i=0;i<3;++i) {
        int cnt[2][2]={};
        for(int x=0;x<8;++x)if((s>>x)&1) {
            int target=bit(x&q), y=(x>>i)&1;
            cnt[y][target]+=7; cnt[1-y][target]++;
        }
        loss[q][i]=min(cnt[0][0],cnt[0][1])+min(cnt[1][0],cnt[1][1]);
    }
    set<Vec> opts;
    Perm ranking={0,1,2};
    do {
        int count[3]={}; int skip=0;
        for(int q=0;q<8;++q) {
            int best=*min_element(loss[q],loss[q]+3);
            for(int i=0;i<3;++i) {
                int r=loss[q][i]-best;
                if(r!=0 && r!=12)throw logic_error("non-affine gap");
            }
            // An affine plane has mass 4 (32 after BSC scaling).
            // Conditional error 16/32 for the best action implies a fair
            // answer and independence from every one-probe receipt.
            if(intervention==1 && best==16) {++skip;continue;}
            if(intervention==2 && best==16) {
                for(int i:ranking) if(i!=0){count[i]++;break;}
                continue;
            }
            for(int i:ranking)if(loss[q][i]==best){count[i]++;break;}
        }
        for(int k=0;k<(skip ? 128:64);++k) {
            Vec v{};
            for(int x=0;x<8;++x)if((s>>x)&1)for(int i=0;i<3;++i)
                v[x]+=count[i]*map8(i,(k>>(2*i))&3,x);
            // A skipped query can still force either constant label.
            if(k>=64)for(int x=0;x<8;++x)if((s>>x)&1)v[x]+=8*skip;
            opts.insert(v);
        }
    }while(next_permutation(ranking.begin(),ranking.end()));
    return vector<Vec>(opts.begin(),opts.end());
}
struct Result{long long visited=0, ties=0;int score=1000000000;Vec posterior{};};
Result solve(int s,bool exact) {
    auto f=exact?affine_updates:free_updates;
    vector<Vec> A=f(s),B=f(255^s),C=f(image(s)),D=f(image(s)^255);
    int base=exact?128:16;
    Result res;
    if(exact)cout<<"candidate counts "<<A.size()<<" "<<B.size()<<" "<<C.size()<<" "<<D.size()<<"\n";
    for(auto&a:A)for(auto&b:B) {
        Vec ab=plusv(a,b);
        for(auto&c:C) {
            Vec abc=plusv(ab,c);
            for(auto&d:D) {
                Vec w=plusv(abc,d);
                int score=terminal(w,base);
                if((res.visited++%16381)==0) {
                    Vec v{};
                    for(int i=0;i<8;i++)v[i]=base-w[i];
                    if(score!=direct_loss(w)+direct_loss(v))throw logic_error("terminal mismatch");
                }
                if(score<res.score) {
                    res.score=score;res.posterior=w;res.ties=1;
                } else if(score==res.score) res.ties++;
            }
        }
    }
    return res;
}
int main() {
    map<int,vector<int>> group;
    // Exactly 128 binary partitions up to relabeling, including a singleton.
    for(int s=1;s<=255;s+=2) {
        int x=direct_loss(ind(s))+direct_loss(ind(s^255));
        if(x!=terminal(ind(s),1))throw logic_error("prefix mismatch");
        group[x].push_back(s);
    }
    int n=0;
    for(const auto& kv:group) {
        cout<<"R1 x 1024 = "<<kv.first<<" : "<<kv.second.size()<<" partitions\n";
        n+=int(kv.second.size());
    }
    if(n!=128 || group.begin()->first!=144 || group[144]!=vector<int>{105,195}
       || group[168].size()!=16)throw logic_error("prefix ledger");
    int global=100000000,blind_global=100000000,pruned=0,relaxed=0;
    long long exact_count=0,blind_count=0,equal_count=0;
    for(auto& kv:group)for(int s:kv.second) {
        int r1=kv.first;
        if(r1+144>326){pruned++;continue;}
        if(r1==144) {
            auto r=solve(s,true);
            int obj=128*r1+r.score;
            cout<<"exact p="<<s<<" leaves="<<r.visited<<" ties="<<r.ties
                <<" R2 x 131072="<<r.score<<" weights";
            for(int x:r.posterior)cout<<" "<<x;
            cout<<"\n";
            exact_count+=r.visited;
            if(r.score!=128*173)throw logic_error("new affine result");
            global=min(global,obj);
            intervention=1;
            auto r2=solve(s,true);
            cout<<"skip blind: "<<r2.score<<"/131072, "<<r2.visited<<" combos\n";
            blind_global=min(blind_global,128*r1+r2.score);
            blind_count+=r2.visited;
            intervention=2;
            auto r3=solve(s,true);
            if(r3.score!=128*182)throw logic_error("equal-budget result changed");
            equal_count+=r3.visited;
            cout<<"other address: "<<r3.score<<"/131072, "<<r3.visited<<" combos\n";
            intervention=0;
        }else{
            // Relax first reward and update: the latter may use a free,
            // unconstrainedly selected noisy bit for the purpose of a lower bound.
            // For any fixed terminal policy, one optimal update per (g,m)
            // suffices, since q and the mask are independent of the latent.
            auto r=solve(s,false);
            cout<<"relax p="<<s<<" R2_lower x 16384="<<r.score<<"\n";
            if(16*r1+r.score<=326*16)throw logic_error("relaxation too weak");
            relaxed++;
        }
    }
    if(global!=317*128 || blind_global!=326*128 || pruned!=110 || relaxed!=16
       || exact_count!=32064032 || blind_count!=98196098 || equal_count!=34395218)
        throw logic_error("coverage check");
    cout<<"pruned="<<pruned<<" relaxed="<<relaxed<<" affine=2"
        <<" exact_combinations="<<exact_count<<"\n";
    cout<<"PASS if an unbiased, uninformative row must skip: sum 326/1024, mean 326/2048; combinations="<<blind_count<<"\n";
    cout<<"PASS if a fair uninformative row must use a different address: sum 326/1024, mean 326/2048; combinations="<<equal_count<<"\n";
    cout<<"PASS minimum sum 317/1024, mean 317/2048. See witness.py for a direct path replay.\n";
}
