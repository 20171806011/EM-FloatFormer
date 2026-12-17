// Exact 16-row design search. Output bits are arbitrary Boolean table w plus
// two prescribed full summary functions. The full 128-row cross-check is separate.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
int par(unsigned x){return __builtin_parity(x);}
int count(unsigned x){return __builtin_popcount(x);}
using Tab=array<int,16>;
using U=uint16_t;
struct Feasible {array<U,4> fixed{},adaptive{};};
struct Eval {
    U qa[16]{};
    Eval(){for(int x=0;x<16;x++)for(int q=0;q<16;q++)if(!par(x&q))qa[x]|=1<<q;}
    Feasible operator()(const Tab &t) {
      U col[7]{};
      for(int j=0;j<7;j++)for(int x=0;x<16;x++)col[j]|=((t[x]>>j)&1)<<x;
      Feasible R{};
      for(int k=0;k<4;k++){
        auto eval=[&](auto&& self,U rows,int d)->U{
          if(!rows)return 0xffff;
          int x=__builtin_ctz(rows);
          U v=0xffff;
          for(unsigned B=rows&(rows-1);B;B&=B-1)v&=qa[x^__builtin_ctz(B)];
          if(d==0)return v;
          for(int j=0;j<7;j++){
            U lo=rows&~col[j],hi=rows&col[j];
            if(lo&&hi)v|=self(self,lo,d-1)&self(self,hi,d-1);
          }
          return v;
        };
        R.adaptive[k]=eval(eval,65535,k);
        for(int S=0;S<128;S++)if(count(S)==k){
          U fibres[128]{};int first[128];
          fill(fibres,fibres+128,0xffff); fill(first,first+128,-1);
          U v=0xffff;
          for(int x=0;x<16;x++){
            int y=t[x]&S;
            if(first[y]<0)first[y]=x;
            else fibres[y]&=qa[x^first[y]];
          }
          for(int x=0;x<16;x++)v&=fibres[t[x]&S];
          R.fixed[k]|=v;
        }
      }
      return R;
    }
};
int fullCoverage(array<U,4> q) {return count(q[3])+3*count(q[2])+3*count(q[1])+count(q[0]);}
void report(const char* name,U w,const Tab& bank,Feasible r){
    cout<<name<<" w="<<w<<" F=[";
    for(int x=0;x<16;x++)cout<<(x?",":"")<<(bank[x]>>4);
    cout<<"] adaptive/fixed="<<fullCoverage(r.adaptive)<<"/"<<fullCoverage(r.fixed)<<" small=";
    for(int k=0;k<4;k++)cout<<" "<<count(r.adaptive[k])<<"/"<<count(r.fixed[k]);
    cout<<"\n";
}
int main(int argc,char**argv){
    const bool balanced = argc==2 && string(argv[1])=="balanced";
    if(argc!=1&&!balanced)return 1;
    U affine[32]{},H[3]{};Eval eval;
    for(int i=0;i<32;i++)for(int x=0;x<16;x++)affine[i]|=par(i&(16+x))<<x;
    for(int x=0;x<16;x++){
      int a=x&1,b=x>>1&1,c=x>>2&1,s=x>>3&1;
      int h=a^b^(balanced?0:c),u=(a*b)^c,v=balanced?((a^b)*c)^a:(b*c)^a;
      H[0]|=(h^(s*u))<<x;
      H[1]|=(h^((1-s)*v))<<x;
    }
    vector<U> crit;
    for(U am:affine)for(U bm:affine){
       U R=~(am^H[0])&~(bm^H[1]);
       if(count(R)>=8)crit.push_back(R);
    }
    sort(crit.begin(),crit.end());crit.erase(unique(crit.begin(),crit.end()),crit.end());
    cout<<"potential_affine_collision_sets="<<crit.size()<<"\n";
    int tested=0,rank3=0,strict=0,nonstrict=0,mixed_allowed=0;
    map<pair<int,int>,int> hist;
    Tab bank{},big{},gap{};int best=-1,bestgap=-1;U bestW=0,gapW=0;Feasible tr{},gr{};
    for(int w=0;w<65536;w+=2){
      if(balanced){
        int cf[8]{};for(int x=0;x<16;x++)cf[(H[0]>>x&1)+2*(H[1]>>x&1)+4*(w>>x&1)]++;
        if(any_of(begin(cf),end(cf),[](int n){return n!=2;}))continue;
      }
      tested++;
      bool ok=true;
      H[2]=w;
      for(int u=1;u<8;u++){
         U t=0;for(int j=0;j<3;j++)if(u>>j&1)t^=H[j];
         if(find(begin(affine),end(affine),t)!=end(affine)){ok=false;break;}
      }
      if(!ok)continue;
      rank3++;
      int m=0;
      for(U S:crit)for(U am:affine)m=max(m,count(S&~(w^am)));
      if(m<=8){
         ++nonstrict;
         if(balanced){
           const vector<int> dirs={3,6,7,9,11,12,13,14,15};
           bool admissible=true;
           for(int x=0;x<16;x++)for(int y=x+1;y<16;y++){
             int fx=(H[0]>>x&1)+2*(H[1]>>x&1)+4*(w>>x&1);
             int fy=(H[0]>>y&1)+2*(H[1]>>y&1)+4*(w>>y&1);
             if(fx==fy && find(dirs.begin(),dirs.end(),x^y)==dirs.end())admissible=false;
           }
           mixed_allowed+=admissible;
           if(w==22964)assert(admissible);
         }
      }
      if(m>=8)continue;
      strict++;
      for(int x=0;x<16;x++)bank[x]=x+16*((H[0]>>x&1)+2*(H[1]>>x&1)+4*(w>>x&1));
      auto r=eval(bank);int a=fullCoverage(r.adaptive),f=fullCoverage(r.fixed);
      hist[{a,f}]++;
      if(a>best){best=a;bestW=w;big=bank;tr=r;}
      if((a-f)*129+a>bestgap){bestgap=(a-f)*129+a;gapW=w;gap=bank;gr=r;}
    }
    if(balanced)cout<<"allowed_on_mixed_projection="<<mixed_allowed<<"\n";
    cout<<"tested="<<tested<<" rank_mod_affine_3="<<rank3<<" affine_cap_at_most_8="<<nonstrict<<" strict_affine_cap_pass="<<strict<<"\n";
    cout<<"adaptive/fixed histogram";for(auto [k,v]:hist)cout<<" "<<k.first<<"/"<<k.second<<":"<<v;cout<<"\n";
    if(strict){report("max_total",bestW,big,tr);report("max_gap_then_total",gapW,gap,gr);}
}
