#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
#include <cassert>
using namespace std;
struct Triple { int x,y,z; int &operator[](int i){return i==0?x:i==1?y:z;} };
mt19937 gen;
unsigned rd(int n){return (uint64_t(gen())*n)>>32;}
double u(){return (gen()+.5)/4294967296.0;}
int N,k,L,G;int occ[2048],pairs[2048],S[576],slot[2048],sz;
Triple t[192];
void add(int v){assert(v && !occ[v]);occ[v]=1;slot[v]=sz;for(int i=0;i<sz;i++) pairs[v^S[i]]++;S[sz++]=v;}
void del(int v){assert(v&&occ[v]);occ[v]=0;S[slot[v]]=S[--sz];slot[S[slot[v]]]=slot[v];for(int i=0;i<sz;i++) pairs[v^S[i]]--;}
void add(Triple p){add(p.x);add(p.y);add(p.z);}
void del(Triple p){del(p.z);del(p.y);del(p.x);}
Triple choose(int fixed=-1) {
 for(;;) {
    int a=fixed<0?rd(N):fixed;
    if(!a||occ[a])continue;
    int b=rd(N),c=a^b;
    if(!b||!c||occ[b]||occ[c])continue;
    return {a,b,c};
 }
}
double cost[577];
double metric(int mode=0){
   double r=0;
   for(int i=0;i<G;i++){
      int a=pairs[t[i].x],b=pairs[t[i].y],c=pairs[t[i].z];
      int m=max(a,max(b,c));
      r+=(cost[a]+cost[b]+cost[c]-cost[m]);
   }
   return r;
}
double Q(double x){return .5*erfc(x/sqrt(2.));}
double h(int w){if(!w)return 0; double mu=sqrt(20.),z=log(w)/(2*mu);return Q(mu-z)+w*Q(mu+z);}
// Deterministic proposal stream. Doubles here guide search only.
int main(int argc,char**argv){
 if (argc!=5) return 2;
 k=atoi(argv[1]);gen.seed(atoi(argv[2]));
 int runs=atoi(argv[3]),steps=atoi(argv[4]);
 if(k<7||k>9||runs!=12||steps!=700000)return 2;
 N=1<<k;L=2048/N; G=192/L;

 assert(G*3<N && k>=7 && k<=9 && runs==12 && steps==700000);
 for(int i=1;i<=576;i++)cost[i]=1e6*h(i*L-1);
 double best=1e15;Triple bestT[192];
 for(int rep=0;rep<runs;rep++){
    for(int i=0;i<G;i++)add(t[i]=choose());
    double curr=metric();
    double bestRun=1e15; Triple runT[192];
    double temp=(rep%3==0?11.:rep%3==1?23.:6.)*sqrt(L),decay=exp(-log(temp/.04)/steps);
    for(int z=0;z<steps;z++){
       int p=rd(G); Triple prev=t[p]; del(prev);
       add(t[p]=choose(rd(4)?prev[rd(3)]:-1));
       double next=metric();
       if(next<=curr || exp((curr-next)/temp)>u()){
          curr=next;
          if(curr<bestRun-1e-7){ bestRun=curr;copy(t,t+G,runT); }
          if(curr<best-1e-7){
             best=curr;copy(t,t+G,bestT);
          }
       }else{ del(t[p]);add(t[p]=prev);}
       temp*=decay;
    }
    printf("%d %d %.4f %.4f\n",k,rep,curr*L,best*L);fflush(stdout);
    printf("TABLE %d %.6f",rep,bestRun*L);
    for(int i=0;i<G;i++)printf(" %d,%d,%d",runT[i].x,runT[i].y,runT[i].z);
    puts("");
    for(int i=0;i<G;i++)del(t[i]);
 }
 for(int i=0;i<G;i++)add(t[i]=bestT[i]);
 printf("FINAL %d %d %.6f\n",k,G,metric()*L);
 for(int i=0;i<G;i++){
   auto p=t[i];
   printf("%d %d %d : %d %d %d\n",p.x,p.y,p.z,pairs[p.x]*L-1,pairs[p.y]*L-1,pairs[p.z]*L-1);
 }
}
