// Standalone historical source-only regression; no model, network or waveform dependencies.
// Run: node stage17_historical_query_audit.mjs

function H(s) {
 const K = [0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
 const ro=(a,n)=>(a>>>n)|(a<<(32-n));
 const bytes = typeof s==="string"?Uint8Array.from(s,c=>c.charCodeAt(0)):s;
 const len=bytes.length, N=((len+9+63)>>>6)<<6; const w=new Int32Array(64);
 const input=new Uint8Array(N);input.set(bytes);input[len]=128;
 const v=new DataView(input.buffer);v.setUint32(N-8,Math.floor(len/536870912));v.setUint32(N-4,len*8);
 for(let i=0;i<N;i+=64){for(let j=0;j<16;j++)w[j]=v.getInt32(i+4*j);for(let j=16;j<64;j++){let a=w[j-15],b=w[j-2];w[j]=w[j-16]+(ro(a,7)^ro(a,18)^(a>>>3))+w[j-7]+(ro(b,17)^ro(b,19)^(b>>>10))}
 let [a,b,c,d,e,f,g,p]=h;for(let j=0;j<64;j++){const t=(p+(ro(e,6)^ro(e,11)^ro(e,25))+((e&f)^(~e&g))+K[j]+w[j])|0;const u=((ro(a,2)^ro(a,13)^ro(a,22))+((a&b)^(a&c)^(b&c)))|0;p=g;g=f;f=e;e=(d+t)|0;d=c;c=b;b=a;a=(t+u)|0}
 const x=[a,b,c,d,e,f,g,p];for(let j=0;j<8;j++)h[j]=(h[j]+x[j])|0}
 return h.map(z=>(z>>>0).toString(16).padStart(8,"0")).join("");
}

function gen32(seed,words=8){
 let entropy=[Number(seed&0xffffffffn)];if(seed>>32n)entropy.push(Number((seed>>32n)&0xffffffffn));
 let hc=0x43b0d7e5;const multA=0x931e8875,L=0xca01f9dd,R=0x4973f715;const m=(a,b)=>Math.imul(a,b)>>>0;
 function hashmix(o){o=(o^hc)>>>0;hc=m(hc,multA);o=m(o,hc);return (o^(o>>>16))>>>0}
 function mix(a,b){let o=(m(L,a)-m(R,b))>>>0;return (o^(o>>>16))>>>0}
 const pool=Array.from({length:4},(_,i)=>hashmix(entropy[i]??0));
 for(let i=0;i<4;i++)for(let j=0;j<4;j++)if(i!==j)pool[j]=mix(pool[j],hashmix(pool[i]));
 for(let i=4;i<entropy.length;i++)for(let j=0;j<4;j++)pool[j]=mix(pool[j],hashmix(entropy[i]));
 hc=0x8b51f9dd;let multB=0x58f38ded;
 return Array.from({length:words},(_,i)=>{let v=(pool[i%4]^hc)>>>0;hc=m(hc,multB);v=m(v,hc);return (v^(v>>>16))>>>0});
}
function PCG(seed){
 const m64=(1n<<64n)-1n,m128=(1n<<128n)-1n,m32=(1n<<32n)-1n;
 const words=gen32(seed),a=[0,2,4,6].map(i=>BigInt(words[i])+(BigInt(words[i+1])<<32n));
 const initial=(a[0]<<64n)+a[1],sinit=(a[2]<<64n)+a[3],increment=((sinit<<1n)|1n)&m128;
 let state=0n;function step(){state=(state*0x2360ed051fc65da44385df649fccf645n+increment)&m128}
 step();state=(state+initial)&m128;step();
 function next64(){step();const hi=state>>64n,z=hi^(state&m64),n=hi>>58n;return ((z>>n)|(z<<(64n-n)))&m64;}
 let hi_cache=-1;function next32(){if(hi_cache>=0){let p=hi_cache;hi_cache=-1;return p;}let w=next64();hi_cache=Number(w>>32n);return Number(w&m32)}
 function bounded(n){if(n===1)return 0;const target=BigInt(n);const t=(1n<<32n)%target;let v;do v=BigInt(next32())*target;while((v&m32)<t);return Number(v>>32n)}
 function interval(i){let mask=i;for(let d of [1,2,4,8,16])mask=(mask|(mask>>>d))>>>0;let a;do a=next32()&mask;while(a>i);return a;}
 function permutation(n){const a=Array.from({length:n},(_,i)=>i);for(let j=n-1;j>0;j--){let i=interval(j);[a[j],a[i]]=[a[i],a[j]];}return a;}
 return {state:()=>[state,increment],next64,next32,bounded,interval,permutation};
}

function derive_seed(p,s,i,k){return BigInt("0x"+H("EMFF_STAGE17_ROUTE_AB_V1|"+p+"|"+s+"|r"+String(i).padStart(5,"0")+"|"+k).slice(0,16));}
function rng(p,s,i,k){return PCG(derive_seed(p,s,i,k));}
const variants=["base","flip_leaf1","flip_leaf2"];
function B1(i,split,v){
 const sg=[i%4>=2,i%2===1];
 return [0,1].map(j=>{
  const reversed=((i+j)%2===1), perturbed=v===variants[j+1], neg=(Number(sg[j])+Number(reversed)+Number(perturbed))%2;
  const order=rng("A2_B1",split,i,"q_"+v+"_"+j).permutation(2);
  return {j,neg,order:String(order),correctLetter:order[0]===neg?"A":"B"};
 });
}
function B2(i,split){
 const qs=rng("B2",split,i,"query");
 return [[[0,1],[2,3]],[[0,2],[1,3]]].map(ee=>{
  const c=[0,0,0,0];
  for(const [a,b] of ee){
   if(qs.bounded(2)){c[b]=-1;c[a]=1}else{c[a]=-1;c[b]=1}
  }
  const delta=qs.bounded(2);
  return {c,delta};
 });
}
function audit(){
 const out={fit:{neg:0,n:0,negEdge:[0,0]},blind:{neg:0,n:0,strict:0,negVariant:{},noContradictorySuffix:[],noBaseFlipIdenticalSuffix:[],contrastBothEdgesRoots:0},B2:{fitJumpCounts:{CLEAN:0,S0:0,S1:0,S2:0,S3:0},same:[],opposite:[],different:[]}};
 for(let i=0;i<384;i++)for(const r of B1(i,"fit","base")){out.fit.n++;out.fit.neg+=r.neg;out.fit.negEdge[r.j]+=r.neg;}
 for(let i=0;i<64;i++){
  const aa=variants.map(v=>B1(i,"blind",v));
  out.blind.neg+=aa.flat().reduce((a,x)=>a+x.neg,0);out.blind.n+=6;
  out.blind.strict+=Number(aa.flat().every(x=>x.neg));
  for(let j=0;j<3;j++){out.blind.negVariant[variants[j]]??=[0,0];for(let e=0;e<2;e++)out.blind.negVariant[variants[j]][e]+=aa[j][e].neg;}
  const has=[0,1].map(j=>{const r=aa.map(a=>a[j]);return r.some(x=>r.some(y=>x.order===y.order && x.neg!==y.neg));});
  const baseHas=[0,1].map(j=>aa[0][j].order===aa[j+1][j].order);
  if(has.every(a=>!a))out.blind.noContradictorySuffix.push(i);
  if(baseHas.every(a=>!a))out.blind.noBaseFlipIdenticalSuffix.push(i);
  if(has.every(Boolean))out.blind.contrastBothEdgesRoots++;
  const v=B2(i,"blind");
  if(v[0].c.every((x,k)=>x===v[1].c[k]))out.B2.same.push(i);
  else if(v[0].c.every((x,k)=>x===-v[1].c[k]))out.B2.opposite.push(i);
  else out.B2.different.push(i);
 }
 for(let i=0;i<384;i++)out.B2.fitJumpCounts[i%2===0?"CLEAN":"S"+(i%4)]++;
 return out;
}

const reference = PCG(42n);
const [seededState, seededInc] = reference.state();
if (seededState!==274674114334540486603088602300644985544n || seededInc!==332724090758049132448979897138935081983n || reference.next64()!==14276969152011380360n || reference.next64()!==8095878257575067585n) throw new Error("PCG64 known-vector mismatch");
if(H("abc")!=="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad") throw new Error("SHA-256 known-vector mismatch");
const actual=audit();
function eqAudit(a,b,message){if(JSON.stringify(a)!==JSON.stringify(b))throw new Error(message);}
eqAudit(actual.fit,{neg:576,n:768,negEdge:[192,384]},"B1 fit");
eqAudit([actual.blind.neg,actual.blind.n,actual.blind.strict],[224,384,0],"B1 blind negative-semantic baseline");
eqAudit(actual.blind.noContradictorySuffix,[2,7,23,58],"B1 roots without any opposite-label identical suffix");
eqAudit(actual.B2.fitJumpCounts,{CLEAN:192,S0:0,S1:96,S2:0,S3:96},"B2 fit jump class counts");
eqAudit(actual.B2.same,[5,9,11,29,38,45,51,55],"B2 coefficient alias same");
eqAudit(actual.B2.opposite,[3,32,36,39,42,46,54,56,61],"B2 coefficient alias negated");
console.log(JSON.stringify(actual, null, 2));
