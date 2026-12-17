// Stage 18 physical development generator. Generator metadata is private to the evaluator; never pass IDs, geometry or registration to model context.
export const physicalDevContract = Object.freeze({"pageSamples":8192,"blockSamples":128,"burstBlocks":4,"burstSamples":512,"halfSamples":256,"snrDb":10,"minimumCoherence":0.5,"jumpCosMargin":0.7,"schema":"stage18.synthetic-dev.physical.v1"});
const pc = physicalDevContract;

function pAssert(ok,msg){if(!ok)throw Error(msg);}

function pMod4(x){return ((x%4)+4)%4;}

function pMix(x){x>>>=0;x^=x>>>16;x=Math.imul(x,0x7feb352d);x^=x>>>15;x=Math.imul(x,0x846ca68b);return (x^(x>>>16))>>>0;}

function pDomain(seed,...tags){
  let h=(seed^0x9e3779b9)>>>0;
  for(const tag of tags){
    const s=String(tag);
    h=pMix((h^s.length)>>>0);
    for(let j=0;j<s.length;++j)h=Math.imul(h^s.charCodeAt(j),0x01000193)>>>0;
  }
  return pMix(h);
}

function pRng(seed,...tags){
  let state=pDomain(seed,...tags);
  return ()=>{state=(state+0x9e3779b9)>>>0;return(pMix(state)+.5)/4294967296;};
}

function pShuffle(a,rng){let y=a.slice();for(let j=y.length-1;j>0;--j){const k=Math.floor(rng()*(j+1));[y[j],y[k]]=[y[k],y[j]];}return y;}

function pIdx(n){return Array.from({length:n},(_,i)=>i);}

function pSelectOptions(classes,rng){return Object.freeze(Object.fromEntries(pShuffle(classes,rng).map((x,i)=>[String.fromCharCode(65+i),x])));}

function pCanon(x){const f=Math.fround(x);return f===0?0:f;}

function pGaussian(rng){
  const m=Math.sqrt(-2*Math.log(rng()));const a=2*Math.PI*rng();
  return [m*Math.cos(a),m*Math.sin(a)];
}

function pSlotGeometry(seed,panel,root,n){
  const rng=pRng(seed,panel,root,"private-timing");
  const gaps=Array.from({length:n-1},()=>6+Math.floor(rng()*7));
  let at=Math.floor(rng()*(61-gaps.reduce((a,b)=>a+b,0)));
  return Object.freeze(pIdx(n).map(i=>{
    const slot=Object.freeze({slot:i,startBlock:at,lengthBlocks:pc.burstBlocks});
    if(i<n-1)at+=gaps[i];return slot;
  }));
}

function pPilot(seed,panel,idx){
  const rng=pRng(seed,panel,idx,"private-pilot");
  const commonRadians=2*Math.PI*rng(), cx=Math.cos(commonRadians),cy=Math.sin(commonRadians);
  const dirs=[[cx,cy],[-cy,cx],[-cx,-cy],[cy,-cx]];
  const base=new Float64Array(2*pc.burstSamples);
  for(let t=0;t<pc.burstSamples;++t){const d=dirs[Math.floor(4*rng())];base[2*t]=d[0];base[2*t+1]=d[1];}
  return base;
}

function pSlotsAtPhase(seed,panel,idx,slotPhases){
  const pilot=pPilot(seed,panel,idx), sigma=Math.sqrt(.5*10**(-pc.snrDb/10));
  return slotPhases.map((p,slot)=>{
    const a=new Float32Array(2*pc.burstSamples), n=pRng(seed,panel,idx,slot,"private-slot-noise");
    for(let t=0;t<pc.burstSamples;++t){const [x,y]=pGaussian(n);a[2*t]=pCanon(pilot[2*t]+sigma*x);a[2*t+1]=pCanon(pilot[2*t+1]+sigma*y);}
    return pRotated(a,p);
  });
}

function pRotated(a,k,firstSample=0){
  const b=a.slice(); const j=pMod4(k);
  for(let t=2*firstSample;t<b.length;t+=2){
    const x=a[t],y=a[t+1];
    if(j===1){b[t]=pCanon(-y);b[t+1]=pCanon(x);}
    else if(j===2){b[t]=pCanon(-x);b[t+1]=pCanon(-y);}
    else if(j===3){b[t]=pCanon(y);b[t+1]=pCanon(-x);}
  }
  return b;
}

function pPlace(slotSignals,slots){
  const iq=new Float32Array(2*pc.pageSamples);
  for(const {slot,startBlock} of slots)iq.set(slotSignals[slot],2*startBlock*pc.blockSamples);
  return iq;
}

function pPage(rootId,pageId,signals,slots){
  return Object.freeze({rootId,pageId,pageReceipt:`${rootId}/${pageId}`,iq:pPlace(signals,slots)});
}

function pCoefficients(edges){
  const c=[0,0,0,0];for(const [u,v]of edges){--c[u];++c[v];}return Object.freeze(c);
}

function pLockedQuery(q){return Object.freeze(q);}

function pBuildB1(seed,n){
  const order=pShuffle(pIdx(n),pRng(seed,"B1","dev","allocation-permutation"));
  const permutations=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
  const roots=[],registration=[];
  for(let i=0;i<n;++i){
    const cell=order[i]%64, family=cell>>>2;
    const rootId=`s18-physical-dev-B1-${i}`, panel="B1";
    const slots=pSlotGeometry(seed,panel,i,3);
    const layout=Object.freeze(permutations[(family+Math.floor(order[i]/64))%6].slice());
    const aliases=Object.freeze(pShuffle(["Larch","Aspen","Cedar"],pRng(seed,panel,i,"private-alias")));
    const [anchor,l0,l1]=layout, signs=[(cell&1)?1:-1,(cell&2)?1:-1], slotPhases=Array(3).fill(0);
    slotPhases[l0]=signs[0]===1?1:3;slotPhases[l1]=signs[1]===1?1:3;
    const base=pSlotsAtPhase(seed,panel,i,slotPhases);
    const variants=[["base",null],["flip0",l0],["flip1",l1]];
    const pages=variants.map(([pageId,affectedSlot])=>{
      const sig=base.map((x,s)=>s===affectedSlot?pRotated(x,2):x);
      return pPage(rootId,pageId,sig,slots);
    });
    const queries=[];
    for(let edgeIndex=0;edgeIndex<2;++edgeIndex){
      const l=layout[edgeIndex+1],direction=(cell&(1<<(edgeIndex+2)))?1:-1;
      const [source,target]=direction===1?[anchor,l]:[l,anchor];
      const options=Object.freeze(cell&(1<<(edgeIndex+4))?{A:"NEG",B:"POS"}:{A:"POS",B:"NEG"});
      for(const [pageId]of variants) queries.push(pLockedQuery({rootId,panel,
        pageId,edgeId:`e${edgeIndex}`,edgeIndex,source,target,direction,aliases,layout,options}));
    }
    roots.push(Object.freeze({rootId,panel,slots,layout,aliases,pages:Object.freeze(pages),queries:Object.freeze(queries)}));
    registration.push(Object.freeze({rootId,panel,basePageId:"base",interventions:Object.freeze(variants.slice(1).map(([pageId,targetSlot])=>
      Object.freeze({pageId,targetSlot,quarterRotation:2,startSampleInBurst:0})))}));
  }
  return {roots,registration};
}

function pBuildB2(seed,n){
  const order=pShuffle(pIdx(n),pRng(seed,"B2","dev","allocation-permutation"));
  const classes=["CLEAN","S0","S1","S2","S3"], roots=[],registration=[];
  for(let i=0;i<n;++i){
    const code=order[i]%64,rootId=`s18-physical-dev-B2-${i}`,panel="B2";
    const slots=pSlotGeometry(seed,panel,i,4);
    const roles=pShuffle([0,1,2,3],pRng(seed,panel,i,"private-slot-permutation"));
    const aliases=Object.freeze(pShuffle(["Birch","Pine","Alder","Oak"],pRng(seed,panel,i,"private-alias")));
    const phases=Array(4).fill(0);
    const gauge=Math.floor(4*pRng(seed,panel,i,"private-common-phase")());
    for(let j=0;j<4;++j)phases[roles[j]]=pMod4(gauge+(j===0?0:((code>>>(2*(j-1)))&3)));
    const clean=pSlotsAtPhase(seed,panel,i,phases), options=pSelectOptions(classes,pRng(seed,panel,i,"jump-choices"));
    const pages=classes.map((label,j)=>pPage(rootId,`jump-${label}`,clean.map((x,s)=>s===j-1?pRotated(x,2,pc.halfSamples):x),slots));
    const queries=classes.map(k=>pLockedQuery({rootId,panel,kind:"jump",pageId:`jump-${k}`,options,aliases}));
    const [a,b,c,d]=roles;
    const matchings=[[[a,b],[c,d]],[[a,c],[b,d]]];
    for(let j=0;j<2;++j){
      const edges=Object.freeze(matchings[j].map(x=>Object.freeze(x)));
      // Use the two bits of x. For each residual pair, a simultaneous x,y
      // shift leaves x-y and z unchanged and cycles x through all four codes.
      // Therefore the two PUBLIC bits are balanced inside each residual fiber.
      // Do not take the z bit: a+b=2z, so publishing z parity fully aliases b.
      const delta=(code>>>j)&1;
      queries.push(pLockedQuery({rootId,panel,kind:"composition",compId:`c${j}`,pageId:"jump-CLEAN",
        options:pSelectOptions([0,1,2,3],pRng(seed,panel,i,j,"composition-choices")),aliases,edges,coefficients:pCoefficients(edges),delta}));
    }
    roots.push(Object.freeze({rootId,panel,slots,aliases,pages:Object.freeze(pages),queries:Object.freeze(queries)}));
    registration.push(Object.freeze({rootId,panel,basePageId:"jump-CLEAN",interventions:Object.freeze(pIdx(4).map(targetSlot=>
      Object.freeze({pageId:`jump-S${targetSlot}`,targetSlot,quarterRotation:2,startSampleInBurst:pc.halfSamples})))}));
  }
  return {roots,registration};
}

export function generateStage18Development({nB1=64,nB2=64,seed}={}){
  pAssert(Number.isInteger(seed)&&seed>=0&&seed<=0xffffffff,"Explicit private uint32 development seed required");
  for(const n of [nB1,nB2])pAssert(Number.isInteger(n)&&n>=64&&n%64===0&&n<=512,"Each model-off development panel requires a multiple of 64 roots (64..512)");
  const b1=pBuildB1(seed,nB1),b2=pBuildB2(seed,nB2);
  return Object.freeze({schema:pc.schema,roots:Object.freeze([...b1.roots,...b2.roots]),registration:Object.freeze([...b1.registration,...b2.registration])});
}

