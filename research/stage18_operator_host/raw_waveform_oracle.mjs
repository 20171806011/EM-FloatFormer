// Independent raw oracle. Does not import the generator, state encoder, renderer, scorer or model.
const oc = Object.freeze({"pageSamples":8192,"blockSamples":128,"burstSamples":512,"halfSamples":256,"minimumCoherence":0.5,"jumpCosMargin":0.7});

function roEnsure(ok,issue){if(!ok)throw TypeError(issue);}

function roCycle(x){return ((x%4)+4)%4;}

function roSign(z){return z!==null&&Math.abs(z[1])>=oc.minimumCoherence&&Math.abs(z[1])>Math.abs(z[0])?(z[1]>0?1:-1):null;}

function roAxis(z){
  if(!z||Math.hypot(z[0],z[1])<oc.minimumCoherence)return null;
  const angle=Math.atan2(z[1],z[0]), position=angle/(Math.PI/2), nearest=Math.round(position);
  return Math.abs(position-nearest)<.25?roCycle(nearest):null; // fail closed near quadrant boundary
}

function roSlotPositions(root){
  if(!Array.isArray(root.slots)||root.slots.length!==(root.panel==="B1"?3:4))throw TypeError(`Malformed geometry for ${root.rootId}`);
  const p=[];
  for(let i=0;i<root.slots.length;++i){
    const s=root.slots[i];
    roEnsure(s.slot===i&&s.lengthBlocks===4&&Number.isInteger(s.startBlock)&&s.startBlock>=0&&s.startBlock<=60,`Bad geometry ${root.rootId}`);
    if(i)roEnsure(s.startBlock-root.slots[i-1].startBlock>=6,`Physical slot guard failed ${root.rootId}`);
    p.push(s.startBlock*oc.blockSamples);
  }
  return p;
}

function roCoherence(iq,positions,u,v,offset=0,length=oc.burstSamples){
  if(!Number.isInteger(u)||!Number.isInteger(v)||u===v||u<0||v<0||u>=positions.length||v>=positions.length)return null;
  let re=0,im=0,nu=0,nv=0;
  const a=2*(positions[u]+offset),b=2*(positions[v]+offset);
  for(let i=0;i<2*length;i+=2){
    const ar=iq[a+i],ai=iq[a+i+1],br=iq[b+i],bi=iq[b+i+1];
    re+=ar*br+ai*bi; im+=ar*bi-ai*br; nu+=ar*ar+ai*ai; nv+=br*br+bi*bi;
  }
  const den=Math.sqrt(nu*nv);
  return den>0&&Number.isFinite(den)?[re/den,im/den]:null;
}

function roRawHalfJump(iq,positions){
  let changed=0;
  const incidence=[0,0,0,0];
  for(let u=0;u<4;++u)for(let v=u+1;v<4;++v){
    const a=roCoherence(iq,positions,u,v,0,oc.halfSamples),
          b=roCoherence(iq,positions,u,v,oc.halfSamples,oc.halfSamples);
    if(!a||!b)return null;
    const da=Math.hypot(...a),db=Math.hypot(...b);
    if(Math.min(da,db)<oc.minimumCoherence)return null;
    const cos=(a[0]*b[0]+a[1]*b[1])/(da*db);
    if(cos < -oc.jumpCosMargin){++changed;++incidence[u];++incidence[v];}
    else if(cos<=oc.jumpCosMargin)return null;
  }
  if(changed===0)return "CLEAN";
  if(changed!==3||incidence.filter(x=>x===3).length!==1||incidence.filter(x=>x===1).length!==3)return null;
  return `S${incidence.indexOf(3)}`;
}

function roObservedComposition(iq,positions,edges,delta){
  if(!Array.isArray(edges)||edges.length!==2||!Number.isInteger(delta)||delta<0||delta>3||
    !edges.every(x=>Array.isArray(x)&&x.length===2)||new Set(edges.flat()).size!==4)return {label:null,witness:null};
  const g=edges.map(([u,v])=>roCoherence(iq,positions,u,v,0,oc.halfSamples));
  const k=g.map(roAxis);
  return {label:k.some(x=>x===null)?null:roCycle(k[0]+k[1]+delta),
    witness:g.every(Boolean)?Object.freeze(g.map(z=>Object.freeze(z))):null};
}

function roSanityPage(page){
  roEnsure(page&&typeof page.pageId==="string"&&typeof page.pageReceipt==="string"&&
    page.iq instanceof Float32Array&&page.iq.length===2*oc.pageSamples,"Invalid interleaved complex page");
  for(const x of page.iq)roEnsure(Number.isFinite(x),"Nonfinite coordinate on physical page");
}

function roCheckPhysicalPair(base, perturbed, at, length){
  const a=base.iq,b=perturbed.iq;let powerEqual=true, exactlyRegistered=true, changed=0;
  for(let t=0;t<oc.pageSamples;++t){
    const x=a[2*t],y=a[2*t+1],r=b[2*t],s=b[2*t+1];
    if(x*x+y*y!==r*r+s*s)powerEqual=false;
    const turn=t>=at&&t<at+length;
    const expectX=turn&&x!==0?-x:x, expectY=turn&&y!==0?-y:y;
    if(!Object.is(r,expectX)||!Object.is(s,expectY))exactlyRegistered=false;
    if(!Object.is(x,r)||!Object.is(y,s))++changed;
  }
  return {powerEqual,exactlyRegistered,changed};
}

function roQueryKey(row){return JSON.stringify([row.rootId,row.panel,row.pageId,row.edgeId??row.compId??row.kind]);}

function roTruthLetter(options,t){return t==null?null:(Object.keys(options??{}).find(k=>options[k]===t)??null);}

function roPickDescriptor(q){
  const common={rootId:q.rootId,panel:q.panel,pageId:q.pageId,aliases:q.aliases,options:q.options};
  if(q.panel==="B1")return {...common,edgeId:q.edgeId,edgeIndex:q.edgeIndex,source:q.source,target:q.target,direction:q.direction,layout:q.layout};
  if(q.kind==="composition")return {...common,kind:q.kind,compId:q.compId,edges:q.edges,coefficients:q.coefficients,delta:q.delta};
  return {...common,kind:q.kind};
}

export function evaluateStage18RawOracle(generated){
  roEnsure(generated?.schema==="stage18.synthetic-dev.physical.v1"&&Array.isArray(generated.roots)&&
    Array.isArray(generated.registration),"Invalid Stage 18 physical raw-oracle export");
  const registration=new Map(), pageKeys=[], queryKeys=new Set(), rootKeys=new Set(), lockedInterventions=[];
  for(const r of generated.registration){roEnsure(!registration.has(r.rootId),`Duplicate registration ${r.rootId}`);registration.set(r.rootId,r);}
  const rows=[], errors=[];
  const counts={nB1:0,nB2:0,physicalPages:0,expectedQueries:0,actualPlannedQueries:0,validRawTruth:0,interventions:0,exactPhysicalInterventions:0,equalPowerInterventions:0,b2ResidualPairs:0,b2ParityViolations:0};
  const jumpClassCounts={CLEAN:0,S0:0,S1:0,S2:0,S3:0};
  const parityResidues=Object.create(null);
  for(const root of generated.roots){
    const rid=root.rootId, panel=root.panel, reg=registration.get(rid);
    roEnsure(typeof rid==="string"&&!rootKeys.has(rid)&&(panel==="B1"||panel==="B2"),"Malformed or duplicated root");
    rootKeys.add(rid);
    roEnsure(reg?.panel===panel,`Missing separate intervention registration ${rid}`);
    const positions=roSlotPositions(root), pages=new Map();
    for(const p of root.pages){
      roSanityPage(p);
      roEnsure(p.rootId===rid&&!pages.has(p.pageId)&&p.pageReceipt===`${rid}/${p.pageId}`,`Unbound physical page ${rid}`);
      pages.set(p.pageId,p);
      pageKeys.push(Object.freeze({rootId:rid,panel,pageId:p.pageId,pageReceipt:p.pageReceipt,
        slots:Object.freeze(root.slots.map(x=>Object.freeze({slot:x.slot,startBlock:x.startBlock,lengthBlocks:x.lengthBlocks})))}));
    }
    const base=pages.get(reg.basePageId);
    roEnsure(base,`Registered base page absent ${rid}`);
    counts[panel==="B1"?"nB1":"nB2"]++;
    counts.physicalPages+=pages.size;counts.actualPlannedQueries+=root.queries.length;
    const expectedPages=panel==="B1"?["base","flip0","flip1"]:["jump-CLEAN","jump-S0","jump-S1","jump-S2","jump-S3"];
    if(pages.size!==expectedPages.length||!expectedPages.every(k=>pages.has(k)))errors.push(`${rid}: incorrect physical page coverage`);
    const totalPlanned=panel==="B1"?6:7;
    counts.expectedQueries+=totalPlanned;
    if(root.queries.length!==totalPlanned)errors.push(`${rid}: incorrect planned query count ${root.queries.length}/${totalPlanned}`);
    const offset=panel==="B1"?0:oc.halfSamples;
    if(reg.interventions.length!==expectedPages.length-1)errors.push(`${rid}: bad intervention count`);
    const seenInterventions=new Set();
    for(const plan of reg.interventions){
      counts.interventions++;
      if(seenInterventions.has(plan.pageId))errors.push(`${rid}: duplicate intervention page`);
      seenInterventions.add(plan.pageId);
      const p=pages.get(plan.pageId);
      if(!p||positions[plan.targetSlot]==null||plan.quarterRotation!==2||plan.startSampleInBurst!==offset){
        errors.push(`${rid}/${plan.pageId}: invalid registered intervention`);continue;
      }
      lockedInterventions.push(Object.freeze({rootId:rid,panel,basePageId:reg.basePageId,pageId:plan.pageId,
        targetSlot:plan.targetSlot,quarterRotation:plan.quarterRotation,startSampleInBurst:plan.startSampleInBurst}));
      const result=roCheckPhysicalPair(base,p,positions[plan.targetSlot]+offset,oc.burstSamples-offset);
      if(result.powerEqual)++counts.equalPowerInterventions;else errors.push(`${rid}/${plan.pageId}: raw pointwise power changed`);
      if(result.exactlyRegistered&&result.changed===oc.burstSamples-offset)++counts.exactPhysicalInterventions;
      else errors.push(`${rid}/${plan.pageId}: raw float32 intervention mismatch`);
    }
    for(const pageId of expectedPages)if(pageId!==reg.basePageId&&!seenInterventions.has(pageId))
      errors.push(`${rid}/${pageId}: no fixed intervention registered`);
    const perRootResiduals=new Map(), perPageSigns=new Map();
    for(const request of root.queries){
      const q=roPickDescriptor(request), key=roQueryKey(q), page=pages.get(q.pageId);
      if(queryKeys.has(key))errors.push(`${key}: duplicate planned item`);else queryKeys.add(key);
      let truthClass=null;
      const extra={}; // never read truthClass/truthLetter/answer from the caller
      if(q.rootId!==rid||q.panel!==panel||!page)errors.push(`${key}: malformed or unbound planned item`);
      else if(panel==="B1"){
        if(!Array.isArray(root.layout)||root.layout.length!==3||new Set(root.layout).size!==3||
          !root.layout.every(s=>Number.isInteger(s)&&s>=0&&s<3))errors.push(`${key}: invalid fixed topology`);
        else {
          const [anchor,...leaves]=root.layout,j=q.edgeIndex;
          if((j!==0&&j!==1)||q.edgeId!==`e${j}`||
            (q.direction===1?!(q.source===anchor&&q.target===leaves[j]):q.direction===-1?!(q.source===leaves[j]&&q.target===anchor):true))
            errors.push(`${key}: directed query disagrees with fixed physical menu`);
          const raw=roCoherence(page.iq,positions,q.source,q.target), z=roSign(raw);
          truthClass=z===1?"POS":z===-1?"NEG":null;
          if(!perPageSigns.has(q.pageId))perPageSigns.set(q.pageId,Object.freeze(leaves.map(k=>roSign(roCoherence(page.iq,positions,anchor,k)))));
          extra.signs=perPageSigns.get(q.pageId);extra.rawDirectedWitness=raw?Object.freeze(raw):null;
        }
      }else if(q.kind==="jump"){
        truthClass=roRawHalfJump(page.iq,positions);
        if(truthClass!==null)++jumpClassCounts[truthClass];
        if(truthClass!==q.pageId.slice(5))errors.push(`${key}: independent raw jump disagrees with preregistered intervention`);
      }else if(q.kind==="composition"){
        const {label,witness}=roObservedComposition(page.iq,positions,q.edges,q.delta);
        truthClass=label;extra.edgeObservations=witness;
        if(q.pageId!=="jump-CLEAN"||!["c0","c1"].includes(q.compId))errors.push(`${key}: composition is not a registered CLEAN-page query`);
        if(label!==null)perRootResiduals.set(q.compId,roCycle(label-q.delta));
      }else errors.push(`${key}: unexpected query kind`);
      const truthLetter=roTruthLetter(q.options,truthClass);
      if(truthLetter===null)errors.push(`${key}: independent raw oracle is ambiguous or has no registered option`);
      else ++counts.validRawTruth;
      rows.push(Object.freeze({...q,...extra,itemId:key,truthClass,truthLetter,truthSource:"INDEPENDENT_RAW_IQ_CPU"}));
    }
    if(panel==="B1"){
      const s0=perPageSigns.get("base")??[],s1=perPageSigns.get("flip0")??[],s2=perPageSigns.get("flip1")??[];
      if(s0.length!==2||s0.some(x=>x===null)||s1[0]!==-s0[0]||s1[1]!==s0[1]||s2[0]!==s0[0]||s2[1]!==-s0[1])
        errors.push(`${rid}: measured target flip or unaffected edge failed`);
    } else if(perRootResiduals.size===2){
      ++counts.b2ResidualPairs;
      const a=perRootResiduals.get("c0"),b=perRootResiduals.get("c1"), k=`${a}|${b}`;
      parityResidues[k]=(parityResidues[k]??0)+1;
      if((a&1)!==(b&1)){++counts.b2ParityViolations;errors.push(`${rid}: raw residual parity failed`);}
    }
  }
  if(rootKeys.size!==registration.size)errors.push("Orphan independent intervention registrations");
  return Object.freeze({ok:errors.length===0&&rootKeys.size>0,schema:"stage18.raw-oracle-receipt.v1",rows:Object.freeze(rows),pageKeys:Object.freeze(pageKeys),interventions:Object.freeze(lockedInterventions),
    checks:Object.freeze({...counts,jumpClassCounts:Object.freeze(jumpClassCounts),parityResidues:Object.freeze(parityResidues)}),errors:Object.freeze(errors)});
}

export function buildStage18TruthSealEnvelope(oracle, rawPageDigests){
  roEnsure(oracle?.ok===true&&oracle.schema==="stage18.raw-oracle-receipt.v1"&&rawPageDigests&&typeof rawPageDigests==="object",
    "Only a passed independent oracle and a complete set of actual raw-page digests can be sealed");
  const lexical=(a,b)=>a<b?-1:a>b?1:0;
  const pages=oracle.pageKeys.map(k=>{
    const rawSha256=rawPageDigests instanceof Map?rawPageDigests.get(k.pageReceipt):rawPageDigests[k.pageReceipt];
    roEnsure(typeof rawSha256==="string"&&/^[0-9a-f]{64}$/.test(rawSha256),`Missing actual raw-waveform digest ${k.pageReceipt}`);
    return {...k,rawSha256};
  }).sort((a,b)=>lexical(a.pageReceipt,b.pageReceipt));
  const entries=oracle.rows.map(({itemId,rootId,panel,pageId,truthClass,truthLetter,edgeId,edgeIndex,source,target,direction,layout,aliases,compId,kind,edges,coefficients,delta,options})=>
    ({itemId,rootId,panel,pageId,edgeId:edgeId??null,edgeIndex:edgeIndex??null,source:source??null,target:target??null,
      direction:direction??null,layout:layout??null,aliases,compId:compId??null,kind:kind??null,edges:edges??null,
      coefficients:coefficients??null,delta:delta??null,
      options:Object.fromEntries(Object.keys(options).sort().map(k=>[k,options[k]])),truthClass,truthLetter}))
    .sort((a,b)=>lexical(a.itemId,b.itemId));
  const interventions=oracle.interventions.slice().sort((a,b)=>lexical(`${a.rootId}/${a.pageId}`,`${b.rootId}/${b.pageId}`));
  return JSON.stringify({domain:"emf-stage18-independent-raw-truth-before-predictions-v1",pages,interventions,entries});
}

