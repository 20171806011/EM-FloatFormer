// Exact deterministic adaptive and nonadaptive depth-three parity coverage.
// 128 source rows, 10 physical binary cells. C++17, no external libraries.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
using namespace std;
using U=__uint128_t;
using Bank=array<int,128>;
const int C[]={1,2,4,8,16,32,64,85,102,120};
int par(unsigned x){return __builtin_parity(x);}
int pop(U x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
struct R {U adaptive=0,fixed=0;};
struct Grader {
  U zero[128]{}; // zero[v] = {q : q.v = 0}
  Grader(){for(int v=0;v<128;v++)for(int q=0;q<128;q++)if(!par(v&q))zero[v]|=U(1)<<q;}
  R operator()(const Bank &E) const {
    U pairval[10][10][4]{}, single[10][2]{}; R res;
    for(int i=0;i<10;i++)for(int j=i+1;j<10;j++)for(int k=j+1;k<10;k++){
      U h[8]; fill(h,h+8,~U(0)); int first[8]; fill(first,first+8,-1);
      for(int x=0;x<128;x++){
        int y=E[x], t=(y>>i&1)+2*(y>>j&1)+4*(y>>k&1);
        if(first[t]<0)first[t]=x;
        else h[t]&=zero[x^first[t]];
      }
      U fixed3=~U(0);for(auto a:h)fixed3&=a;res.fixed|=fixed3;
      for(int a=0;a<2;a++)for(int b=0;b<2;b++){
        pairval[i][j][a+2*b]|=h[a+2*b]&h[a+2*b+4];
        pairval[i][k][a+2*b]|=h[a+4*b]&h[a+4*b+2];
        pairval[j][k][a+2*b]|=h[2*a+4*b]&h[2*a+4*b+1];
      }
    }
    for(int i=0;i<10;i++)for(int j=i+1;j<10;j++)for(int a=0;a<2;a++){
      auto p=pairval[i][j];single[i][a]|=p[a]&p[a+2];single[j][a]|=p[2*a]&p[2*a+1];
    }
    for(int i=0;i<10;i++)res.adaptive|=single[i][0]&single[i][1];
    return res;
  }
};
Bank baseline(){Bank E{};for(int x=0;x<128;x++)for(int i=0;i<10;i++)E[x]|=par(x&C[i])<<i;return E;}
void masks(U s){cout<<"[";bool comma=false;for(int q=0;q<128;q++)if((s>>q)&1){if(comma)cout<<",";cout<<q;comma=true;}cout<<"]";}
void report(string label,R r,U base){
 cout<<label<<" adaptive="<<pop(r.adaptive)<<" fixed="<<pop(r.fixed)<<" gain=";masks(r.adaptive&~base);cout<<" adaptive_only=";masks(r.adaptive&~r.fixed);cout<<" missing=";masks(~r.adaptive);cout<<"\n";
}
bool linear_component(array<int,8> f,int t){
 for(int a=0;a<8;a++){bool yes=true;for(int z=0;z<8;z++)if(par(t&f[z])!=par(a&z))yes=false;if(yes)return true;}return false;
}
int main(int argc,char**argv){
 Grader g;Bank B=baseline();R b=g(B);
 if(argc==2){ifstream in(argv[1]);Bank E{};for(int &word:E)if(!(in>>word)||word<0||word>=1024)throw runtime_error("expected 128 ten-bit decimal words");string extra;if(in>>extra)throw runtime_error("extra item");report("input",g(E),b.adaptive);return 0;}
 report("affine",b,b.adaptive);
 const int old[]={1,2,0,1,0,0,0,1,0,3,0,2,0,0,2,3};
 Bank E=B;for(int x=0;x<128;x++){int z=((x>>2)&1)+2*((x>>4)&1)+4*(x&1)+8*((x>>1)&1);E[x]^=old[z]<<7;}
 R ref=g(E);report("pinned-rank2",ref,b.adaptive);assert(pop(b.adaptive)==120&&pop(ref.adaptive)==83);
 // Designed five-control switch at the sharp affine-agreement boundary.
 for(int x=0;x<128;x++){
   int a=x&1,j=x>>1&1,s=x>>3&1,h=a*j;
   int l=j^(s*(h^(x>>6&1))), u=a^((1-s)*(h^(x>>2&1)));
   E[x]=B[x]^((l+2*u)<<7);
 }
 R routed=g(E);report("routed-cap64",routed,b.adaptive);assert(pop(routed.adaptive)==91 && pop(routed.fixed)==83);
 // Quotient constant XOR translations (f(0)=0); filter scalar-linear maps.
 map<int,int> hist,gain,delta;map<pair<int,int>,int> joint;
 int tested=0,ntables=0,best=-1,bestg=-1,besta=-1;string desc,descg,desca;R rbest{},rbestg{},rbesta{};
 array<int,8> f{0,0,1,1,2,2,3,3};do{
   if(f[0]||linear_component(f,1)||linear_component(f,2)||linear_component(f,3))continue;
   ntables++;
   for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)for(int k=j+1;k<7;k++){
     for(int x=0;x<128;x++){int z=(x>>i&1)+2*(x>>j&1)+4*(x>>k&1);E[x]=B[x]^(f[z]<<7);}
     R r=g(E);int n=pop(r.adaptive),p=pop(r.adaptive&~b.adaptive),a=pop(r.adaptive&~r.fixed);
     hist[n]++;gain[p]++;delta[a]++;joint[{p,n}]++;tested++;
     auto name=[&](){string s="bits="+to_string(i)+","+to_string(j)+","+to_string(k)+" F=";for(int v:f)s+=char('0'+v);return s;};
     if(n>best){best=n;desc=name();rbest=r;}
     if(p*129+n>bestg){bestg=p*129+n;descg=name();rbestg=r;}
     if(a*129+n>besta){besta=a*129+n;desca=name();rbesta=r;}
   }
 }while(next_permutation(f.begin(),f.end()));
 cout<<"canonical_tables="<<ntables<<" control_triples=35 candidates="<<tested<<"\n";
 auto dump=[](string s,auto& h){cout<<s;for(auto [k,v]:h)cout<<" "<<k<<":"<<v;cout<<"\n";};
 dump("adaptive_histogram",hist);dump("gained_over_reference_histogram",gain);dump("adaptive_minus_fixed_histogram",delta);
 cout<<"for_each_gain_best_total";for(auto [p,c]:gain){int mx=0;for(auto [pn,ct]:joint)if(pn.first==p)mx=max(mx,pn.second);cout<<" "<<p<<":"<<mx;}cout<<"\n";
 report("highest total "+desc,rbest,b.adaptive);report("highest baseline gain, then total "+descg,rbestg,b.adaptive);report("largest adaptive gap, then total "+desca,rbesta,b.adaptive);

 // Four-control GF(4) product: a strict-global-agreement family.
 // GF(4) polynomial basis 1,t, t^2=t+1; affine shifts use no constants
 // (complementing fixed physical slots cannot change feasibility).
 auto mul4=[](int u,int v){int t=((u<<1)&3)^((u&2)?3:0);return ((v&1)?u:0)^((v&2)?t:0);};
 map<int,int> bh,bg,ba;int bc=0,btop=-1;string bname;R br{};
 for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)for(int k=j+1;k<7;k++)for(int l=k+1;l<7;l++)
 for(int u=0;u<16;u++)for(int v=0;v<16;v++){
   for(int x=0;x<128;x++){
     int z=(x>>i&1)+2*(x>>j&1)+4*(x>>k&1)+8*(x>>l&1);
     int f=mul4(z&3,z>>2)^par(u&z)^(2*par(v&z)); E[x]=B[x]^(f<<7);
   }
   R r=g(E);int n=pop(r.adaptive),p=pop(r.adaptive&~b.adaptive),a=pop(r.adaptive&~r.fixed);
   assert(r.adaptive==ref.adaptive && r.fixed==ref.fixed); // exact masks, not just counts
   bh[n]++;bg[p]++;ba[a]++;bc++;
   if(n>btop){btop=n;bname="bits="+to_string(i)+","+to_string(j)+","+to_string(k)+","+to_string(l)+" slopes="+to_string(u)+","+to_string(v);br=r;}
 }
 cout<<"bent_control_quads=35 shift_pairs=256 candidates="<<bc<<"\n";
 dump("bent_adaptive_histogram",bh);dump("bent_gained_over_reference_histogram",bg);dump("bent_adaptive_minus_fixed_histogram",ba);
 report("bent highest total "+bname,br,b.adaptive);
}
