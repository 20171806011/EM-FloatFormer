
#include <bits/stdc++.h>
using namespace std;
using A=array<int,9>; using S=array<int,3>;
struct Fixture{A F;int early;};
struct Code{A f[3][3],T[3];array<int,4> M,N;int mask;};
vector<A> perms;
vector<int> ball[9];
int coord(int u,int i){return i?u%3:u/3;}
int distance9(int x,int y){return (coord(x,0)!=coord(y,0))+(coord(x,1)!=coord(y,1));}
int act(int u,int op){if(!op)return u;if(op<4)return 3*(op-1)+u%3;return u/3*3+op-4;}
int mod(int a){return (a%3+3)%3;}
int update_cost(const S& x,const S& y){
 for(int a=0;a<7;a++){bool ok=1;for(int i=0;i<3;i++)ok&=(act(x[i],a)==y[i]);if(ok)return 0;}
 for(int side=0;side<2;side++){bool ok=1;for(int v=0;v<3;v++){bool works=0;for(int a=0;a<7;a++){bool p=1;for(int i=0;i<3;i++)if(coord(x[i],side)==v)p&=(act(x[i],a)==y[i]);works|=p;}ok&=works;}if(ok)return 1;}
 return 2;
}
vector<A> read_options(A p){
 A zero{};bool id=1;for(int u=0;u<9;u++)id&=(p[u]==u);if(id)return {zero};
 vector<A> v;for(int side=0;side<2;side++){A c{};for(int x=0;x<3;x++){bool works=0;for(int a=0;a<7;a++){bool ok=1;for(int u=0;u<9;u++)if(coord(u,side)==x)ok&=(act(u,a)==p[u]);works|=ok;}for(int u=0;u<9;u++)if(coord(u,side)==x)c[u]=(works?1:2);}
 if(v.empty()||v[0]!=c)v.push_back(c);}return v;
}
vector<Fixture> prefixes(size_t &raw){
 struct Pat{S v;int mask,c;};set<string> candidates;
 for(int a:ball[0])for(int b:ball[0])if(a!=b)for(int c:ball[0])if(c!=a&&c!=b){S x={a,b,c};vector<Pat> p;
 for(int i:ball[a])for(int j:ball[b])if(i!=j)for(int k:ball[c])if(k!=i&&k!=j){S y={i,j,k};int t=update_cost(x,y);if(t<2)p.push_back({y,(1<<i)|(1<<j)|(1<<k),t});}
 for(auto u:p)for(auto v:p)if(!(u.mask&v.mask))for(auto w:p)if(!((u.mask|v.mask)&w.mask)){string s;for(int i=0;i<3;i++){s+=char('0'+u.v[i]);s+=char('0'+v.v[i]);s+=char('0'+w.v[i]);}s+=char('0'+u.c+2*v.c+4*w.c);candidates.insert(s);}
 }
 raw=candidates.size();
 vector<S> P;S u={0,1,2};do{P.push_back(u);}while(next_permutation(u.begin(),u.end()));vector<A> grids;
 for(int sw=0;sw<2;sw++)for(int a=0;a<2;a++)for(int b=0;b<2;b++){A g{};for(int t=0;t<9;t++){int x=coord(t,sw),y=coord(t,1-sw);g[t]=3*((a&&x)?3-x:x)+((b&&y)?3-y:y);}grids.push_back(g);}
 vector<Fixture> reps;
 while(!candidates.empty()){string s=*candidates.begin();Fixture f{};for(int i=0;i<9;i++)f.F[i]=s[i]-'0';f.early=s[9]-'0';reps.push_back(f);
 for(auto pa:P)for(auto pb:P)for(auto grid:grids){string z;int m=0;for(int a=0;a<3;a++)for(int b=0;b<3;b++)z+=char('0'+grid[f.F[3*pa[a]+pb[b]]]);for(int b=0;b<3;b++)m|=((f.early>>pb[b]&1)<<b);z+=char('0'+m);candidates.erase(z);}
 }
 return reps;
}
vector<Code> codes(size_t &allcount){
 vector<array<int,4>> P;for(auto a:{1,2})for(auto b:{1,2})for(auto c:{1,2})for(auto d:{1,2})if(mod(a*d-b*c))P.push_back({a,b,c,d});
 vector<Code> z;for(int i=0;i<8;i++)for(int j=i;j<8;j++){A co{};auto E=P[i];for(int k=0;k<4;k++)E[k]=mod(E[k]-P[j][k]);if(mod(E[0]*E[3]-E[1]*E[2]))continue;
 int va=E[0],vb=E[2];if(!va&&!vb){va=E[1];vb=E[3];}
 for(int a=0;a<9;a++)co[a]=mod(va*(a%3)-vb*(a/3));
 for(int mask=0;mask<(i==j?1:8);mask++){if(i!=j&&(mask==0||mask==7))continue;Code X{};X.M=P[i];X.N=P[j];X.mask=mask;for(int c=0;c<3;c++)for(int d=0;d<3;d++)X.f[c][d].fill(-1);
 for(int s=0;s<9;s++){auto M=(mask>>co[s]&1)?P[j]:P[i];for(int a=0;a<3;a++)for(int b=0;b<3;b++){int c=mod(M[0]*a+M[1]*b+s/3),d=mod(M[2]*a+M[3]*b+s%3);assert(X.f[c][d][3*a+b]==-1);X.f[c][d][3*a+b]=s;}}
 ++allcount;bool ok=1;for(int d=0;d<3;d++){for(int t=0;t<9;t++)X.T[d][X.f[0][0][t]]=X.f[0][d][t];for(int c=0;c<3;c++)for(int t=0;t<9;t++)ok&=(X.T[d][X.f[c][0][t]]==X.f[c][d][t]);}
 if(ok)z.push_back(X);
 }}
 return z;
}
template<class F> bool each_matching(const array<int,9>& allowed,F callback){
 A p{};array<int,9> order{};iota(order.begin(),order.end(),0);
 sort(order.begin(),order.end(),[&](int a,int b){return __builtin_popcount((unsigned)allowed[a])<__builtin_popcount((unsigned)allowed[b]);});
 function<bool(int,int)> rec=[&](int i,int taken){if(i==9)return callback(p);int u=order[i],m=allowed[u]&~taken;for(;m;m&=m-1){int v=__builtin_ctz((unsigned)m);p[u]=v;if(rec(i+1,taken|(1<<v)))return true;}return false;};
 return rec(0,0);
}
void print(A u){cout<<"[";for(int i=0;i<9;i++)cout<<(i?",":"")<<u[i];cout<<"]";}
int main(int argc,char**argv){
 ofstream cert; if(argc>1) cert.open(argv[1]);
 array<int,9> bs{};for(int u=0;u<9;u++)for(int v=0;v<9;v++)if(distance9(u,v)<=1){ball[u].push_back(v);bs[u]|=1<<v;}
 each_matching(bs,[&](A p){perms.push_back(p);return false;});
 size_t all=0,raw=0;auto C=codes(all);auto R=prefixes(raw);
 cout<<"{\"prefix_pairs_raw\":"<<raw<<",\"prefix_representatives\":"<<R.size()<<",\"endpoint_codes_before_separability\":"<<all<<",\"endpoint_codes_after_separability\":"<<C.size()<<",\"rook_permutations\":"<<perms.size()<<",";
 long long pc=0,bc=0,qc=0;bool found=0; array<long long,10> hall{};
 for(auto& f:R)for(auto& G:C)for(auto& P0:perms){++pc;A K{},Kinv{};for(int i=0;i<9;i++)K[G.f[0][0][i]]=P0[f.F[i]];for(int i=0;i<9;i++)Kinv[K[i]]=i;
 A P[3];P[0]=P0;bool ok=1;for(int c=1;c<3;c++){for(int i=0;i<9;i++){int j=K[G.f[c][0][i]];P[c][f.F[i]]=j;if(distance9(f.F[i],j)>1)ok=0;}}if(!ok)continue;
 auto p0=read_options(P[0]),p1=read_options(P[1]),p2=read_options(P[2]);vector<A> caps; bool preok=false;
 for(auto A0:p0)for(auto A1:p1)for(auto A2:p2){A b{};b.fill(3);A w[]={A0,A1,A2};
 for(int c=0;c<3;c++)for(int i=0;i<9;i++){int j=P[c][f.F[i]];b[j]=min(b[j],3-((f.early>>(i%3))&1)-w[c][f.F[i]]);}
 if(*min_element(b.begin(),b.end())>=1)caps.push_back(b);}
 if(caps.empty())continue;
 ++bc;A TT[3],allow=bs;for(int d=0;d<3;d++)for(int u=0;u<9;u++){TT[d][u]=K[G.T[d][Kinv[u]]];allow[TT[d][u]]&=bs[u];}
 int defect=0,defect_mask=0;
 for(int mask=1;mask<512;mask++){int seen=0,d=__builtin_popcount((unsigned)mask);for(int t=0;t<9;t++)if(mask>>t&1)seen|=allow[t];
 if(__builtin_popcount((unsigned)seen)<d&&(!defect||d<defect)){defect=d;defect_mask=mask;}}
 ++hall[defect];
 if(cert){auto arr=[&](const auto& v){cert<<"[";bool first=true;for(int x:v){if(!first)cert<<",";first=false;cert<<x;}cert<<"]";};
 cert<<"{\"F\":";arr(f.F);cert<<",\"early\":"<<f.early<<",\"P0\":";arr(P0);cert<<",\"M\":";arr(G.M);cert<<",\"N\":";arr(G.N);
 cert<<",\"coset_mask\":"<<G.mask<<",\"terminal_allowed_masks\":";arr(allow);cert<<",\"terminal_Hall_subset\":"<<defect_mask<<"}\n";}
 found=each_matching(allow,[&](A Q0){++qc;A Q[3];vector<A> o[3];
 for(int d=0;d<3;d++){for(int u=0;u<9;u++)Q[d][u]=Q0[TT[d][u]];o[d]=read_options(Q[d]);}
 for(auto b:caps){bool survives=1;for(int d=0;d<3;d++){bool any=0;for(auto x:o[d]){bool v=1;for(int u=0;u<9;u++)v&=(x[u]<=b[u]);any|=v;}survives&=any;}
 if(survives){cout<<"\"witness\":{\"F\":";print(f.F);cout<<",\"early\":"<<f.early<<",\"P\":[";for(int j=0;j<3;j++){if(j)cout<<",";print(P[j]);}cout<<"],\"Q\":[";for(int j=0;j<3;j++){if(j)cout<<",";print(Q[j]);}cout<<"]},";return true;}
 }return false;});
 if(found)goto exitloop;
 }
 exitloop:cout<<"\"terminal_minimum_Hall_defect_sizes\":[";for(int j=0;j<10;j++){if(j)cout<<",";cout<<hall[j];}cout<<"],";cout<<"\"prefix_endpoint_P0_candidates\":"<<pc<<",\"with_middle_read_budget\":"<<bc<<",\"final_Q0_candidates\":"<<qc<<",\"worst_at_most_3_feasible\":"<<(found?"true":"false")<<"}\n";
}
