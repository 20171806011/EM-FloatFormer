// Independent synthetic dev adversary. No new blind data, no GPU.
// This file expects the final scorer module beside it; adjust import basename if packaged differently.
import { scoreWrongParent } from "./wrong_parent_scorer.mjs";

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
const VAR=["base","flip1","flip2"], signs=["NEG","POS"];
const signBit=(root,e,v)=>root.sign[e]^(root.dir[e]?1:0)^(v==="flip"+(e+1)?1:0);
const options=(opt)=>opt?["POS","NEG"]:["NEG","POS"];
function querySpec(root,e,v){
 const [u0,w0]=["X",["Y","Z"][e]];const [u,w]=root.dir[e]?[w0,u0]:[u0,w0];
 const map=options(root.opt[e]);
 const qbytes=Array.from("Query "+u+">"+w+" options A="+map[0]+" B="+map[1],c=>c.charCodeAt(0));
 // state: parent seal changes under phase but independently of question; stable shape and root binding.
 const parent=root.id+"/"+v;
 return {rootId:root.id,edge:e,variant:v,u,w,map,qbytes,parent,truth:signs[signBit(root,e,v)]};
}
function makeB1(){
 return Array.from({length:64},(_,i)=>({id:"b1d"+i,sign:[i&1,i>>1&1],dir:[i>>2&1,i>>3&1],opt:[i>>4&1,i>>5&1]})).map(r=>({...r,q:VAR.flatMap(v=>[0,1].map(e=>querySpec(r,e,v)))}));
}

function challenge(scoreWrongParent,makeB1,H){
 const ps=["base","flip0","flip1"], out={};
 function mul([a,b],[c,d]){return [a*c-b*d,a*d+b*c];}
 function conj([a,b]){return [a,-b];}
 function phase(k){return [[1,0],[0,1],[-1,0],[0,-1]][(k+4)%4];}
 function good(root,index,topology){
   const rootId=root.id+":"+topology, dis=topology==="disjoint4";
   const p0=index%4, p1=(3*index+1)%4;
   const chosen=dis?[[0,1],[2,3]]:[[0,1],[0,2]];
   const a1=root.sign[0]?3:1,a2=root.sign[1]?3:1;
   const truth=(x,a,b)=>mul(conj(x[a]),x[b])[1]>0?"POS":"NEG";
   const states=ps.map((k,i)=>{
      const xs=dis?[phase(p0),phase(p0+a1),phase(p1),phase(p1+a2)]:[phase(p0),phase(p0+a1),phase(p0+a2)];
      if(i){const flipSlot=chosen[i-1][1];xs[flipSlot]=mul(xs[flipSlot],[-1,0]);}
      const gram=xs.flatMap((u,a)=>xs.slice(a+1).map(v=>mul(conj(u),v)));
      return {xs,gram,pageId:k};
   });
   const parents=states.map((s,i)=>{
      const seal=H(JSON.stringify(s.gram));
      return {pageId:s.pageId,parentId:rootId+"-p"+i,pageReceipt:H(JSON.stringify([rootId,s.xs])),prefillCount:1,sealBefore:seal,sealAfter:seal};
   });
   const rows=states.flatMap((s,i)=>chosen.map(([from,to],e)=>{
      const [a,b]=root.dir[e]?[to,from]:[from,to], edgeId="e"+e;
      const suffixIds=Array.from("directed phase S"+a+">S"+b+"; opt:"+root.opt[e],c=>c.charCodeAt(0));
      const options=root.opt[e]?{A:"POS",B:"NEG"}:{A:"NEG",B:"POS"};
      const truthClass=truth(s.xs,a,b),truthLetter=options.A===truthClass?"A":"B";
      const {parentId,sealBefore,sealAfter}=parents[i];
      return {rootId,pageId:s.pageId,edgeId,source:a,target:b,suffixIds,options,truthClass,truthLetter,parentId,childId:rootId+"-child-"+i+"-"+e,parentSealBefore:sealBefore,parentSealAfter:sealAfter,response:{decodeStatus:"READY",stopReason:"EOS",rawFinal:" "+truthLetter+"\r\n"}}
   }));
   return {rootId,parents,rows};
 }
 const muts={
   gold:{want:"PASS",mutate:f=>{}},
   negative:{want:"FAIL",orientation:"CONSTANT",mutate:f=>{for(let r of f.rows)r.response.rawFinal=r.options.A==="NEG"?"A":"B"}},
   optionBias:{want:"FAIL",orientation:"CONSTANT",mutate:f=>{for(let r of f.rows)r.response.rawFinal="A"}},
   reverse:{want:"FAIL",orientation:"REVERSE",mutate:f=>{for(let r of f.rows)r.response.rawFinal=r.truthLetter==="A"?"B":"A"}},
   wrongParent:{want:"INVALID_RECEIPT",mutate:f=>{f.rows[4].parentId=f.parents[0].parentId}},
   noEOS:{want:"FAIL",mutate:f=>{f.rows[3].response.stopReason="CAP_INITIAL"}},
   aliasedSuffix:{want:"INVALID_RECEIPT",mutate:f=>{for(let r of f.rows)if(r.edgeId==="e1")r.suffixIds=f.rows[0].suffixIds}},
   wrongSuffix:{want:"INVALID_RECEIPT",mutate:f=>{f.rows[2].suffixIds=[...f.rows[2].suffixIds,88]}},
   format:{want:"FAIL",orientation:"INVALID",mutate:f=>{f.rows[0].response.rawFinal=f.rows[0].truthLetter+"\u00a0";}},
   offTargetWrong:{want:"FAIL",mutate:f=>{f.rows[3].response.rawFinal=f.rows[3].truthLetter==="A"?"B":"A"}},
   sameDigestAcrossPages:{want:"INVALID_RECEIPT",mutate:f=>{for(let p of f.parents)p.sealBefore=p.sealAfter="shared_digest";for(let r of f.rows)r.parentSealBefore=r.parentSealAfter="shared_digest";}},
   wrongTruthType:{want:"INVALID_RECEIPT",mutate:f=>{f.rows[0].truthLetter=[f.rows[0].truthLetter];}},
 };
 const fr=makeB1();let assertions=0;
 const ck=(b,n)=>{assertions++;if(!b)throw Error(n);};
 for(let idx=0;idx<fr.length;idx++)for(let topology of ["star3","disjoint4"])for(const [m,{want,orientation,mutate}] of Object.entries(muts)){
  const f=good(fr[idx],idx,topology);mutate(f);const bytes=JSON.stringify(f);const r=scoreWrongParent(f,{topology});
  out[m]??={};out[m][r.status]=(out[m][r.status]??0)+1;
  ck(r.status===want,m+" got "+r.status);ck(bytes===JSON.stringify(f),"mutated input "+m);
  if(m==="reverse")ck(r.pairChecks.every(x=>x.mereAffectedFlip&&!x.affectedCorrectFlip),m);
  if(m==="offTargetWrong")ck(r.score.affectedCorrectFlips===2&&r.score.unaffectedCorrectStabilities===1,m);
  if(orientation)ck(r.pairChecks.some(p=>p.orientation===orientation),"orientation "+m+" "+JSON.stringify(r.pairChecks));
 }
 return {out,assertions};
}

console.log(JSON.stringify(challenge(scoreWrongParent,makeB1,H),null,2));
