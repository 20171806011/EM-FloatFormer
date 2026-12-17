
// Stage 17 synthetic periodic reference regression. No third-party dependencies.
// Run: node research/dec17_stage17_late_reference/periodic_fold_regression.mjs
// Candidate sealing and the compact reader are separate functions; the raw exact oracle is for audit only.
// This is a synthetic preflight, not the model/prefill runner and not a result on the Stage 17 Fresh set.
// Complex samples are interleaved real/imag numbers. Slot identity is array order.
// Law: a late 32-bin nonzero reference repeats exactly over the 512-sample page.
// 10^(-10) is an intentionally overgenerous binary64 arithmetic allowance, not model uncertainty.
const N=512, P=32, M=N/P, S=32767, SLOT_BYTES=4*P;
// Every supplied row is valid; order identifies roles. Four rows = 512 bytes, no mask.
// A future four-slot optional validity mask would cost four bits (one serialized byte).
// The fixed auditor uses tau=4/5 and margin=1/20, inclusive for matches.
const TAU=0.8, MARGIN=0.05;
const FOLD_ERROR=Math.sqrt(2*P)/(2*S), GUARD=1e-10, ERROR=FOLD_ERROR+GUARD;
function check(a,n,name) {
  if (!a || a.length!==2*n || !Array.from(a).every(Number.isFinite))
    throw new RangeError(name+": expected "+(2*n)+" finite interleaved numbers");
  return a;
}
function reference(r){
  if(r?.length===2*P) return check(r,P,"reference");
  check(r,N,"reference");
  for(let i=2*P;i<2*N;i++) if(r[i]!==r[i%(2*P)]) throw new RangeError("non-periodic reference");
  return Array.from(r).slice(0,2*P);
}
function normalized(a,allowZero){
  let scale=0; for(const x of a) scale=Math.max(scale,Math.abs(x));
  if(scale===0){
    if(!allowZero) throw new RangeError("zero-norm reference");
    return new Float64Array(a.length);
  }
  const v=Float64Array.from(a,x=>x/scale);
  let e=0; for(const x of v) e+=x*x;
  const z=Math.sqrt(e);
  for(let i=0;i<v.length;i++)v[i]/=z;
  return v;
}
function seal(candidates){
  if(!Array.isArray(candidates)||!candidates.length)throw new RangeError("at least one slot is required");
  const out=new Uint8Array(candidates.length*SLOT_BYTES), dv=new DataView(out.buffer);
  candidates.forEach((x,s)=>{
    const a=normalized(check(x,N,"candidate"),true);
    for(let j=0;j<2*P;j++){
      let f=0; for(let i=j;i<2*N;i+=2*P) f+=a[i];
      const code=Math.max(-S,Math.min(S,Math.round(S*f/Math.sqrt(M))));
      dv.setInt16(s*SLOT_BYTES+2*j,code,true);
    }
  });
  return out;
}
function readSealed(bytes,r){
  if(!(bytes instanceof Uint8Array)||!bytes.length||bytes.length%SLOT_BYTES)
    throw new RangeError("invalid sealed byte length");
  const p=normalized(reference(r),false);
  const dv=new DataView(bytes.buffer,bytes.byteOffset,bytes.byteLength);
  const rows=[];
  for(let off=0;off<bytes.length;off+=SLOT_BYTES){
    let re=0,im=0,es=0;
    for(let j=0;j<P;j++){
      const cr=dv.getInt16(off+4*j,true),ci=dv.getInt16(off+4*j+2,true);
      if(cr===-32768||ci===-32768)throw new RangeError("invalid symmetric i16 code");
      const a=cr/S,b=ci/S, c=p[2*j],d=p[2*j+1];
      es+=a*a+b*b;
      re+=a*c+b*d; im+=a*d-b*c;
    }
    if(Math.sqrt(es)>1+ERROR+GUARD)throw new RangeError("invalid fold norm");
    const score=Math.hypot(re,im);
    rows.push({slot:off/SLOT_BYTES,score,lo:Math.max(0,score-ERROR),hi:Math.min(1,score+ERROR)});
  }
  if(rows.every(x=>x.hi<TAU))return {decision:"NO_MATCH",rows};
  const win=rows.find(x=>x.lo>=TAU&&rows.every(y=>y===x||x.lo-y.hi-GUARD>=MARGIN));
  if(win)return {decision:"MATCH",slot:win.slot,rows};
  const lowers=rows.map(x=>x.lo).sort((a,b)=>b-a);
  const maxUpper=rows.reduce((m,x)=>Math.max(m,x.hi),0);
  const plausible=rows.filter(x=>x.hi>=TAU&&x.hi>=lowers[0]).map(x=>x.slot);
  if(lowers[1]>=TAU&&maxUpper-lowers[1]+GUARD<MARGIN)
    return {decision:"AMBIGUOUS_GAP",plausible,rows};
  return {decision:"UNCERTAIN",plausible,rows};
}

// Independent raw exact-dyadic oracle. Does not call the fold, serializer, float normalization,
// or compact score. Every finite IEEE-754 double is an integer times 2^-1074.
const binary=new DataView(new ArrayBuffer(8));
const HM=(1n<<52n)-1n;
function dyadic(z){
  binary.setFloat64(0,z,false);
  const bits=binary.getBigUint64(0,false), expo=Number((bits>>52n)&2047n);
  let m=bits&HM;
  if(expo)m=(m+(1n<<52n))<<BigInt(expo-1);
  return bits>>63n ? -m : m;
}
function rawExact(candidates,r){
  if(!Array.isArray(candidates)||!candidates.length)throw new RangeError("at least one slot is required");
  const p=Array.from(reference(r),dyadic);
  const rp=p.reduce((n,v)=>n+v*v,0n)*BigInt(M);
  if(!rp)throw new RangeError("zero-norm reference");
  const scores=candidates.map(x=>{
    check(x,N,"candidate");
    let re=0n,im=0n,e=0n;
    for(let i=0;i<2*N;i+=2){
      const a=dyadic(x[i]), b=dyadic(x[i+1]), c=p[i%(2*P)],d=p[(i+1)%(2*P)];
      re+=a*c+b*d; im+=a*d-b*c; e+=a*a+b*b;
    }
    return e ? {n:re*re+im*im,d:rp*e} : {n:0n,d:1n};
  });
  const cmp=(a,b)=>a.n*b.d-b.n*a.d;
  const rank=scores.map((_,i)=>i).sort((i,j)=>{const c=cmp(scores[i],scores[j]);return c>0n?-1:c<0n?1:0;});
  const win=scores[rank[0]];
  const clears=a=>25n*a.n>=16n*a.d; // compare squared score to (4/5)^2
  if(!clears(win))return {decision:"NO_MATCH"};
  const ids=rank.filter(i=>cmp(win,scores[i])===0n);
  if(ids.length>1)return {decision:"TIE",slots:ids};
  if(rank.length===1)return {decision:"MATCH",slot:rank[0]};
  const second=scores[rank[1]];
  // sqrt(A)-sqrt(B) >= 1/20 iff h=A-B-(1/20)^2 >= 0
  // and h^2 >= 4B*(1/20)^2; evaluate both inequalities as integers.
  const hn=400n*(win.n*second.d-second.n*win.d)-win.d*second.d;
  const hd=400n*win.d*second.d;
  if(hn>=0n&&100n*second.d*hn*hn>=second.n*hd*hd)
    return {decision:"MATCH",slot:rank[0]};
  return {decision:clears(second)?"AMBIGUOUS_GAP":"UNCERTAIN"};
}

function waveform(fn){
  const a=new Float64Array(2*N);
  for(let k=0;k<N;k++){const [x,y]=fn(k);a[2*k]=x;a[2*k+1]=y;}
  return a;
}
function gram(x){
  return x.map(a=>x.map(b=>{
    let re=0,im=0;
    for(let i=0;i<a.length;i+=2){
      re+=a[i]*b[i]+a[i+1]*b[i+1];
      im+=a[i]*b[i+1]-a[i+1]*b[i];
    }
    return [re,im]; // fixture arithmetic is exact integer arithmetic
  }));
}
function runSelfTests(){
  let assertions=0;
  const ok=(p,msg)=>{assertions++;if(!p)throw Error(msg);};
  const eq=(x,y,msg)=>ok(JSON.stringify(x)===JSON.stringify(y),msg);
  function reject(fn,msg){let threw=false;try{fn();}catch(e){if(!(e instanceof RangeError))throw e;threw=true;}ok(threw,msg);}
  const quadrants=[[1,0],[0,1],[-1,0],[0,-1]];
  const d=k=>k%2?-1:1, f=k=>Math.floor(k/2)%2?-1:1;
  const scaled=(k,s)=>quadrants[k%4].map(x=>x*s);
  const X=[k=>1,d,f,k=>d(k)*f(k)].map(g=>waveform(k=>scaled(k,g(k))));
  const Y=X.map(x=>waveform(k=>[d(k)*x[2*k],d(k)*x[2*k+1]]));
  const legacyState=z=>JSON.stringify({
    power:z.map(w=>Array.from({length:N},(_,k)=>w[2*k]**2+w[2*k+1]**2)),
    gramFull:gram(z),gramFirst:gram(z.map(w=>w.slice(0,N))),gramSecond:gram(z.map(w=>w.slice(N)))
  });
  eq(legacyState(X),legacyState(Y),"identical full/half Gram and pointwise power through legacy serializer");
  const gx=gram(X),gy=gram(Y);
  eq(gx,gy,"exact Gram collision");
  eq(gx,Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>[i===j?512:0,0])),"four retained orthogonal roles");
  const xb=seal(X),yb=seal(Y);
  ok(xb.length===512&&yb.length===512,"four intact 128-byte slot rows");
  ok(xb.some((v,i)=>v!==yb[i]),"seal must not collapse the Gram collision");
  const oldX=xb.slice(),oldY=yb.slice();
  for(const [x,b,order] of [[X,xb,[0,1,2,3]],[Y,yb,[1,0,3,2]]]){
    X.forEach((r,i)=>{
      eq(rawExact(x,r),{decision:"MATCH",slot:order[i]},"raw late-read role "+i);
      const p=readSealed(b,r.slice(0,2*P));
      eq([p.decision,p.slot],["MATCH",order[i]],"compact late-read role "+i);
      ok(p.rows[order[i]].lo<=1&&p.rows[order[i]].hi===1,"unit score enclosure");
    });
  }
  eq(Array.from(xb),Array.from(oldX),"four late queries leave the first sealed state untouched");
  eq(Array.from(yb),Array.from(oldY),"four late queries leave the second sealed state untouched");
  const alternate=w=>Float64Array.from(w,(v,i)=>v*(Math.floor(i/(2*P))%2?-1:1));
  const offX=X.map(alternate),offY=Y.map(alternate);
  eq(legacyState(offX),legacyState(offY),"off-family legacy collision");
  eq(Array.from(seal(offX)),Array.from(seal(offY)),"off-family fold collision survives serialization");
  ok(seal(offX).every(v=>v===0),"off-family candidates lie in fold nullspace");
  eq(gram([offX[0],...offX])[0],[[512,0],[512,0],[0,0],[0,0],[0,0]],"off-family direct raw peak at slot 0");
  eq(gram([offX[0],...offY])[0],[[512,0],[0,0],[512,0],[0,0],[0,0]],"off-family direct raw peak swaps to slot 1");
  reject(()=>readSealed(seal(offX),offX[0]),"off-family collision reference is not admitted");
  const missing=waveform(k=>scaled(k,Math.floor(k/4)%2?-1:1));
  for(const [x,b] of [[X,xb],[Y,yb]]){
    eq(rawExact(x,missing),{decision:"NO_MATCH"},"raw absent");
    eq(readSealed(b,missing).decision,"NO_MATCH","compact absent");
  }
  const tied=waveform(k=>[-X[0][2*k+1],X[0][2*k]]);
  const tiepack=[X[0],tied,X[2]];
  eq(rawExact(tiepack,X[0]),{decision:"TIE",slots:[0,1]},"raw true tie above threshold");
  const uncertain=readSealed(seal(tiepack),X[0]);
  eq([uncertain.decision,uncertain.plausible],["AMBIGUOUS_GAP",[0,1]],"compact ambiguous gap, not exact tie");
  const mix=(a,b)=>Float64Array.from(X[0],(v,i)=>a*v+b*X[1][i]);
  eq(rawExact([X[0],mix(1,0.2)],X[0]).decision,"AMBIGUOUS_GAP","raw non-tie close gap");
  eq(readSealed(seal([X[0],mix(1,0.2)]),X[0]).decision,"AMBIGUOUS_GAP","compact non-tie close gap");
  eq(rawExact([X[0],mix(1,0.4)],X[0]).decision,"MATCH","raw sufficient gap");
  eq(readSealed(seal([X[0],mix(1,0.4)]),X[0]).decision,"MATCH","compact sufficient gap");
  eq(rawExact([mix(4,3)],X[0]),{decision:"MATCH",slot:0},"raw exact threshold inclusive");
  eq(readSealed(seal([mix(4,3)]),X[0]).decision,"UNCERTAIN","compact threshold boundary");
  const onlyOneQualifies=[mix(0.82,Math.sqrt(1-0.82**2)),mix(0.79,Math.sqrt(1-0.79**2))];
  eq(rawExact(onlyOneQualifies,X[0]).decision,"UNCERTAIN","raw only one qualifies, small gap");
  eq(readSealed(seal(onlyOneQualifies),X[0]).decision,"UNCERTAIN","compact only one qualifies, small gap");
  const gapExactly=Float64Array.from(X[0],(v,i)=>19*v+5*X[1][i]+3*X[2][i]+2*X[3][i]+missing[i]);
  eq(rawExact([X[0],gapExactly],X[0]).decision,"MATCH","raw gap exactly 1/20 inclusive");
  eq(readSealed(seal([X[0],gapExactly]),X[0]).decision,"UNCERTAIN","compact exact gap needs uncertainty");
  const theta=0.37, c=Math.cos(theta),s=Math.sin(theta);
  const rotated=waveform(k=>[c*X[0][2*k]-s*X[0][2*k+1],s*X[0][2*k]+c*X[0][2*k+1]]);
  eq(rawExact(X,rotated),{decision:"MATCH",slot:0},"raw late global phase rotation");
  eq(readSealed(xb,rotated).slot,0,"compact late global phase rotation");
  const rotatedSlot=seal([X[3],rotated]); 
  eq(readSealed(rotatedSlot,X[0]).slot,1,"compact actual phase rotation of slot");
  const wild=waveform(k=>[Math.sin(k*0.831)+2*Math.cos(k*0.57),Math.cos(k*0.423)-Math.sin(k*1.347)]);
  const dirty=Float64Array.from(X[0],(v,i)=>v+0.22*wild[i]);
  const outside=Float64Array.from(missing,(v,i)=>v+0.12*wild[i]);
  eq(rawExact([outside,dirty,wild],X[0]),{decision:"MATCH",slot:1},"raw arbitrary nonperiodic candidates");
  eq(readSealed(seal([outside,dirty,wild]),X[0]).slot,1,"compact arbitrary nonperiodic candidates");
  eq(readSealed(seal([outside,wild]),X[0]).decision,"NO_MATCH","nonperiodic absent");
  const big=Float64Array.from(X[1],v=>v*1e300),tiny=Float64Array.from(X[0],v=>v*Number.MIN_VALUE);
  eq(rawExact([big,tiny],X[0]),{decision:"MATCH",slot:1},"raw finite extreme scales");
  eq(readSealed(seal([big,tiny]),X[0]).slot,1,"compact finite extreme scales");
  eq(readSealed(seal([new Float64Array(2*N)]),X[0]).decision,"NO_MATCH","zero candidate");
  const changed=X[0].slice();changed[2*P]+=0.1;
  reject(()=>readSealed(xb,changed),"nonperiodic reference must be denied");
  reject(()=>readSealed(xb,new Float64Array(2*P)),"zero reference must be denied");
  reject(()=>readSealed(xb.subarray(1),X[0]),"invalid byte size must be denied");
  const corrupt=xb.slice();new DataView(corrupt.buffer).setInt16(0,-32768,true);
  reject(()=>readSealed(corrupt,X[0]),"out-of-contract i16 must be denied");
  return {assertions,slots:4,slot_bytes:SLOT_BYTES,total_bytes:xb.length,p:P,n:N,
    quantization_bound:FOLD_ERROR,guard:GUARD,gram_diagonal:512,
    raw_and_compact_late_role_orders:[[0,1,2,3],[1,0,3,2]],
    threshold:TAU,margin:MARGIN,tie:"raw TIE; compact AMBIGUOUS_GAP",scope:"synthetic periodic references only"};
}

export { N, P, SLOT_BYTES, TAU, MARGIN, FOLD_ERROR, seal, readSealed, rawExact, runSelfTests };
if (typeof process !== "undefined" && process.argv[1]) {
  const {pathToFileURL}=await import("node:url");
  if(pathToFileURL(process.argv[1]).href===import.meta.url) console.log(JSON.stringify(runSelfTests(),null,2));
}
