/** The only model-off candidate entry. No network or model code at runtime. */
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { fileURLToPath } from 'node:url';
import { validateB1Fixtures,validateB2Fixtures,scoreQueryAuditMotherRoots,runQueryAuditSelfTest } from './query_audit/query_audit.mjs';
import { generateStage18Development } from './physical_generator.mjs';
import { evaluateStage18RawOracle,buildStage18TruthSealEnvelope } from './raw_waveform_oracle.mjs';
import * as receipt from './stage18_receipts.mjs';

const KNOWN_ASSETS=Object.freeze({
  'tokenizer.json':'c0382117ea329cdf097041132f6d735924b697924d6f6fc3945713e96ce87539',
  'tokenizer_config.json':'c91efca15ceff6e9ee9424db58a6f59cd41294e550a86cbd07e3c1fb500b34f9',
  'config.json':'479dcf0c5286339e41ad3992cd08ae88a467c4187587936248e2b7c96283484b'
});
const SYSTEM='Read the observed waveform table, answer the late question, and output exactly one allowed label.';
const hash=x=>createHash('sha256').update(x).digest('hex');
const json=x=>JSON.stringify(x);
const requireOK=(x,msg)=>{if(!x)throw new Error(msg);};
const block=128;
const pageSize=8192;
const armNames=['FULL','POWER','NULL'];
const structuredContext=Object.freeze({mode:'OFFICIAL_BASE_CHATML_NO_TOOLS',padding:'NONE',attention:'CAUSAL_ALL_ACTIVE',position:'ZERO_BASED_CONTIGUOUS',gate:'NO_ADAPTER_MODEL_OFF'});
function effectiveInput({prefixIds,suffixIds,choices,context=structuredContext}) {
  return hash(json({prefixIds,suffixIds,choices,context}));
}
const optionNames={POS:'Positive quadrature (positive imaginary)',NEG:'Negative quadrature (negative imaginary)',CLEAN:'No half-window sign change',S0:'Change at slot 0',S1:'Change at slot 1',S2:'Change at slot 2',S3:'Change at slot 3'};
const q=(v,s)=>Math.round(v*s);
const key=(x)=>json([x.rootId,x.pageId,x.edgeId??x.compId??'jump']);
const physicalId=(rootId,pageId)=>json([rootId,pageId]);

function readFrontEnd(iq,arm) {
  requireOK(iq instanceof Float32Array&&iq.length===pageSize*2,'unexpected I/Q shape');
  if(arm==='NULL')return {starts:[],slots:[],pairs:[],detector:'MASKED'};
  const nr=new Float64Array(pageSize/block);
  for(let i=0;i<pageSize;i++){
    const a=iq[2*i],b=iq[2*i+1];
    requireOK(Number.isFinite(a)&&Number.isFinite(b),'nonfinite physical sample');
    nr[i>>7]+=(a*a+b*b)/block;
  }
  const starts=[];
  for(let i=0;i<nr.length;){
    if(nr[i]<.35){i++;continue;}
    let j=i+1;while(j<nr.length&&nr[j]>=.35)j++;
    requireOK(j-i===4,'AMBIGUOUS_WINDOW: mis-sized run before prefill');
    starts.push(i);i=j;
  }
  requireOK(starts.length===3||starts.length===4,'MISSING_OR_OVERFLOW before prefill');
  for(let i=1;i<starts.length;i++)requireOK(starts[i]-starts[i-1]>=5,'AMBIGUOUS_WINDOW: guard overlap');
  const slots=starts.map((st,i)=>[i,st,q((nr[st]+nr[st+1])/2,1000),q((nr[st+2]+nr[st+3])/2,1000)]);
  const pairs=[];
  for(let a=0;a<starts.length;a++)for(let b=a+1;b<starts.length;b++){
    const row=[a,b];
    for(let h=0;h<2;h++){
      let re=0,im=0,r0=0,r1=0;
      if(arm==='FULL')for(let k=h*256;k<(h+1)*256;k++){
        const i=2*(starts[a]*block+k),j=2*(starts[b]*block+k);
        const x=iq[i],y=iq[i+1],u=iq[j],v=iq[j+1];
        re+=x*u+y*v;im+=x*v-y*u;r0+=x*x+y*y;r1+=u*u+v*v;
      }
      const norm=Math.sqrt(r0*r1);
      row.push(norm>0?q(re/norm,127):0,norm>0?q(im/norm,127):0);
    }
    pairs.push(row);
  }
  return {starts,slots,pairs,detector:'OK'};
}

function readQuantizedTable(front,x){
  function directed(u,v,h){
    const row=front.pairs.find(r=>r[0]===Math.min(u,v)&&r[1]===Math.max(u,v));
    requireOK(!!row&&u!==v,'unknown directed slot pair');
    return [row[2+2*h],row[3+2*h]*(u<v?1:-1)];
  }
  function phase([r,i]){
    if(Math.abs(r)===Math.abs(i))return null;
    return Math.abs(r)>Math.abs(i)?(r>0?0:2):(i>0?1:3);
  }
  if(x.panel==='B1'){
    const im=directed(x.source,x.target,0)[1]+directed(x.source,x.target,1)[1];
    return im>0?'POS':im<0?'NEG':null;
  }
  if(x.kind==='composition'){
    const values=x.edges.map(([u,v])=>phase(directed(u,v,0)));
    return values.includes(null)?null:((values[0]+values[1]+x.delta)%4+4)%4;
  }
  const changed=[];
  for(const row of front.pairs){
    const a=phase([row[2],row[3]]),b=phase([row[4],row[5]]);
    if(a===null||b===null)return null;
    const d=(b-a+4)%4;
    if(d!==0&&d!==2)return null;
    if(d===2)changed.push(row.slice(0,2));
  }
  if(!changed.length)return 'CLEAN';
  const incident=front.starts.map((_,i)=>i).filter(i=>changed.length===front.starts.length-1&&changed.every(e=>e.includes(i)));
  return incident.length===1?'S'+incident[0]:null;
}

function prefixFor(front){
  // All arms use the exact same serializer; arm is carried out-of-band.
  // The agent receives no ground-truth signs, options mapping, root ID, or raw oracle witness in its prefix.
  const groups=['Observed physical operator record.','Status: '+front.detector,'Slots (id,start_block,power_h0,power_h1):'];
  for(let i=0;i<4;i++)groups.push((front.slots[i]??[i,-1,0,0]).join(' '));
  groups.push('Pairs (id1,id2,Re_h0,Im_h0,Re_h1,Im_h1):');
  for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
    const row=front.pairs.find(x=>x[0]===i&&x[1]===j)??[i,j,0,0,0,0];
    groups.push(row.join(' '));
  }
  return groups.join('\n')+'\n\n';
}

function renderedQuery(x) {
  let question;
  if(x.panel==='B1')question='Question: classify the directed total coherence from slot '+x.source+' to slot '+x.target+'.';
  else if(x.kind==='jump')question='Question: find the slot with a half-window sign change, or report no change.';
  else {
    requireOK(x.kind==='composition'&&Array.isArray(x.edges),'unrecognized B2 question');
    question='Question: take the first-half relative phases of the directed slot pairs '+x.edges.map(([i,j])=>i+' to '+j).join(' and ')+', add their quarter-turn codes and offset '+x.delta+', modulo 4.';
  }
  const options=Object.keys(x.options).sort();
  requireOK(options.length>=2&&options.length<=5&&options.every((x,i)=>x==='ABCDE'[i]),'bad option set');
  const late=question+'\n'+options.map(c=>c+') '+(optionNames[x.options[c]]??String(x.options[c]))).join('\n');
  return {question,options,late};
}

function tokenize(input,assetDir,decodeExamples={}) {
  const cmd=spawnSync(process.env.PYTHON??'python3',[fileURLToPath(new URL('./qwen_tokenize.py',import.meta.url)),assetDir],
    {input:json({rows:input,expectedAssets:KNOWN_ASSETS,decodeExamples}),encoding:'utf8',maxBuffer:32*1024*1024,timeout:120_000});
  if(cmd.error||cmd.status!==0)throw new Error('TOKENIZER_NOT_VERIFIED: '+(cmd.stderr??cmd.error?.message??'unknown failure'));
  const response=JSON.parse(cmd.stdout);
  requireOK(json(response.assets)===json(KNOWN_ASSETS)&&response.rows.length===input.length,'Tokenizer output provenance/count mismatch');
  return response;
}
const clone=x=>structuredClone(x);
const display=(checks,name,x)=>checks.push({test:name,pass:Boolean(x)});

function provenanceSeal(oracleRows) {
  // The ledger stays private; only a pass/fail recomputation leaves this process.
  const frozen=Object.freeze(oracleRows.map(x=>Object.freeze({id:key(x),truthClass:x.truthClass,truthLetter:x.truthLetter})));
  const seal=hash(json(frozen));
  const pristine=new Map(frozen.map(x=>[x.id,x]));
  requireOK(pristine.size===oracleRows.length,'duplicate oracle truth key');
  return Object.freeze({check:rows=> rows.length===pristine.size && rows.every(x=>{
    const r=pristine.get(key(x));return !!r&&r.truthClass===x.truthClass&&r.truthLetter===x.truthLetter;
  })&&new Set(rows.map(key)).size===pristine.size&&hash(json(frozen))===seal,
  truthFor:id=>pristine.get(id)});
}

// This reducer must be called only on a source-attested audited packet; even then
// it reports conditional receipt results, never grants model admission.
export function evaluateNativeB1Claims(audited,lockedRows) {
  if(!audited?.receiptIntegrity||audited?.receiptStatus!=='RECEIPTS_CONSISTENT')
    return {status:'NOT_RUN_OR_INVALID_RECEIPTS',nativeGatePass:false};
  const b1=lockedRows.filter(x=>x.panel==='B1');
  const frames=new Map(audited.frames.filter(x=>x.arm==='FULL').map(x=>[x.queryId,x]));
  const mapped=b1.flatMap(x=>{
    const frame=frames.get(key(x));
    return frame?[{...x,legal:frame.receiptUsable===true&&frame.legal===true,answerLetter:frame.letter}]:[];
  });
  const all=scoreQueryAuditMotherRoots(b1,mapped);
  let affectedCorrect=0,unaffectedCorrectStable=0,plannedEdges=0;
  for(const base of b1.filter(x=>x.pageId==='base')){
    const affected=b1.find(x=>x.rootId===base.rootId&&x.edgeId===base.edgeId&&x.pageId==='flip'+base.edgeIndex);
    const unaffected=b1.find(x=>x.rootId===base.rootId&&x.edgeId===base.edgeId&&x.pageId==='flip'+(1-base.edgeIndex));
    plannedEdges++;
    const check=x=>{
      if(!x)return false;
      const f=frames.get(key(x));
      return f?.receiptUsable===true&&f.legal===true&&f.letter===x.truthLetter;
    };
    if(check(base)&&check(affected)&&affected.truthClass!==base.truthClass)affectedCorrect++;
    if(check(base)&&check(unaffected)&&unaffected.truthClass===base.truthClass)unaffectedCorrectStable++;
  }
  return {status:'CONDITIONAL_RECEIPT_RESULTS',nativeGatePass:false,strictRoots:all.strictRoots,rootDenominator:all.nRoots,
    queryDenominator:all.nQueries,missingQueries:all.missingQueries,illegalQueries:all.illegalQueries,
    affectedCorrect,unaffectedCorrectStable,plannedEdges};
}

function publicB2OffsetAudit(rows) {
  const groups=new Map(), joint=new Map(), forward=new Map(), reverse=new Map();
  for(const r of rows)if(r.panel==='B2'&&r.kind==='composition'){
    if(!groups.has(r.rootId))groups.set(r.rootId,[]);
    groups.get(r.rootId).push(r);
  }
  for(const g of groups.values()){
    requireOK(g.length===2&&g.some(r=>r.compId==='c0')&&g.some(r=>r.compId==='c1'),'B2 duplicate composition disclosure');
    const a=g.find(r=>r.compId==='c0'),b=g.find(r=>r.compId==='c1'),ra=(a.truthClass-a.delta+4)%4,rb=(b.truthClass-b.delta+4)%4;
    const k=json([a.delta,b.delta]),f=json([a.delta,b.delta,ra]),r=json([a.delta,b.delta,rb]),j=json([a.delta,b.delta,ra,rb]);
    requireOK(a.delta>=0&&a.delta<2&&b.delta>=0&&b.delta<2&&(ra%2===rb%2),'shared residual parity or public offset invariant violated');
    joint.set(j,(joint.get(j)??0)+1);
    if(!forward.has(f))forward.set(f,new Set());
    if(!reverse.has(r))reverse.set(r,new Set());
    forward.get(f).add(rb);reverse.get(r).add(ra);
  }
  return {ok:joint.size===32&&[...joint.values()].every(v=>v===groups.size/32)&&
       forward.size===16&&reverse.size===16&&[...forward.values(),...reverse.values()].every(v=>v.size===2),
    roots:groups.size,jointCells:joint.size,perCell:[...new Set(joint.values())],
    forwardConditionalSupports:[...new Set([...forward.values()].map(x=>x.size))],
    reverseConditionalSupports:[...new Set([...reverse.values()].map(x=>x.size))]};
}
function cacheOff(plan, adapter) {
  requireOK(typeof receipt.createNativeRuntimeAuditor==='function','Source provenance receipt audit not linked');
  return receipt.createNativeRuntimeAuditor(plan,adapter).auditReceipts(null);
}

export function runStage18Preflight(assetDir,seed) {
  requireOK(Number.isSafeInteger(seed)&&seed>=0&&seed<=0xffffffff,'Set STAGE18_DEV_SEED to a locally selected uint32 (do not publish it)');
  const source=generateStage18Development({nB1:64,nB2:64,seed});
  const readPageDigests=()=>new Map(source.roots.flatMap(root=>root.pages.map(page=>[
    page.pageReceipt,hash(new Uint8Array(page.iq.buffer,page.iq.byteOffset,page.iq.byteLength))
  ])));
  const rawDigests=readPageDigests();
  const oracle=evaluateStage18RawOracle(source);
  requireOK(oracle?.ok&&Array.isArray(oracle.rows),'raw oracle failed: '+json(oracle?.errors?.slice(0,3)));
  const physicalTruthSeal=hash(buildStage18TruthSealEnvelope(oracle,rawDigests));
  const seal=provenanceSeal(oracle.rows);
  const rawMap=new Map(oracle.rows.map(x=>[key(x),x]));
  const pages=source.roots.flatMap(root=>root.pages.map(page=>({root,page,eventId:physicalId(root.rootId,page.pageId)})));
  requireOK(new Set(pages.map(p=>p.eventId)).size===pages.length,'physical events duplicate');
  const toTokenize=[], bindings=[];
  const sourceProjection=new Map();let cleanQuantizedAgreement=0;
  for(const {root,page,eventId} of pages)for(const arm of armNames) {
    const front=readFrontEnd(page.iq,arm);
    if(arm==='FULL'){
      requireOK(root.slots.every((x,i)=>front.starts[i]===x.startBlock),'registered physical slots are not the detected starts');
    }
    const pre=prefixFor(front);
    for(const x of root.queries.filter(x=>x.pageId===page.pageId)){
      const {question,options,late}=renderedQuery(x);
      const id=key(x);const expected=rawMap.get(id);
      requireOK(!!expected,'oracle does not cover a physical query');
      // Only the production descriptor/render input is given to the tokenizer.
      toTokenize.push({pre,late,system:SYSTEM,options});
      bindings.push({arm,eventId,question,late,id,rootId:x.rootId,pageId:x.pageId});
      if(arm==='FULL'){
        requireOK(readQuantizedTable(front,x)===expected.truthClass,'independent raw oracle and actual rendered quantized table disagree for '+x.panel);
        cleanQuantizedAgreement++;
        sourceProjection.set(id,{...x,question,late});
      }
    }
  }
  requireOK(sourceProjection.size===oracle.rows.length,'generation and oracle differ in query coverage');
  const frameProbes={legal:[32],duplicate:[32,32],space:[220,32],unexpectedSpecial:[151644,32],newline:[198,32],unknown:[999999999]};
  const token=tokenize(toTokenize,assetDir,frameProbes);
  const perArm={FULL:new Map(),POWER:new Map(),NULL:new Map()};
  const preIdsByEvent={FULL:new Map(),POWER:new Map(),NULL:new Map()};
  bindings.forEach((b,i)=>{
    const t=token.rows[i];
    requireOK(t.fullCount===t.prefixIds.length+t.suffixIds.length,'split size differs');
    requireOK(!perArm[b.arm].has(b.id),'duplicate bound query');
    const physicalPre=json(t.prefixIds);
    if(preIdsByEvent[b.arm].has(b.eventId))requireOK(preIdsByEvent[b.arm].get(b.eventId)===physicalPre,'same physical page got different pre-question prefix');
    preIdsByEvent[b.arm].set(b.eventId,physicalPre);
    // Hash the exact effective CPU rendered input and complete allowed-letter decoding context.
    // Do not mix root/page labels into this key, because controls prove equality across pages.
    const inputKey=effectiveInput(t);
    perArm[b.arm].set(b.id,{...b,prefixIds:t.prefixIds,suffixIds:t.suffixIds,choices:t.choices,inputKey});
  });
  const anchorToken=perArm.FULL.values().next().value;
  requireOK(anchorToken?.choices?.A===32,'Expected fixed actual ChatML context choice token ID');
  requireOK(token.decoded.legal.raw==='A'&&token.decoded.unexpectedSpecial.raw.includes('<|im_start|>')&&token.decoded.unknown.raw===null,'Raw token decode lost framing evidence');
  const rows=oracle.rows.map(row=>{
    const id=key(row),q=perArm.FULL.get(id),p=perArm.POWER.get(id),n=perArm.NULL.get(id);
    requireOK(q&&p&&n&&json(q.suffixIds)===json(p.suffixIds)&&json(q.suffixIds)===json(n.suffixIds)&&json(q.choices)===json(p.choices)&&json(q.choices)===json(n.choices),'structured control changes the actual suffix/choice tokens');
    return {...row,question:q.question,suffix:q.late,suffixTokenIds:q.suffixIds,controlInputKey:p.inputKey,nullInputKey:n.inputKey};
  });
  requireOK(seal.check(rows)&&hash(buildStage18TruthSealEnvelope(oracle,readPageDigests()))===physicalTruthSeal,'physical waveform or oracle truth mutated after tokenization');
  const b1=rows.filter(x=>x.panel==='B1'),b2=rows.filter(x=>x.panel==='B2');
  const v1={expectedRoots:64,requireTokenIds:true,requireControlKeys:true},v2={...v1,requirePhysicalWitness:true,requireBalancedJoint:true};
  const a=validateB1Fixtures(b1,v1),b=validateB2Fixtures(b2,v2);
  const abn=validateB1Fixtures(b1.map(x=>({...x,controlInputKey:x.nullInputKey})),v1),bbn=validateB2Fixtures(b2.map(x=>({...x,controlInputKey:x.nullInputKey})),v2);
  requireOK(a.ok&&b.ok&&abn.ok&&bbn.ok,'Actual input audit failed: '+json([a.errors?.slice(0,3),b.errors?.slice(0,3),abn.errors?.slice(0,3),bbn.errors?.slice(0,3)]));
  const checks=[];
  const publicOffsetAudit=publicB2OffsetAudit(b2);
  display(checks,'actual public offset blocks cannot determine the second B2 residual',publicOffsetAudit.ok);
  const offsetMutant=b2.map(x=>{
    if(x.kind!=='composition'||x.compId!=='c1')return x;
    const other=b2.find(z=>z.rootId===x.rootId&&z.compId==='c0');
    const a=(other.truthClass-other.delta+4)%4,b=(x.truthClass-x.delta+4)%4;
    const leaked=((a+b)%4)/2;
    return {...x,delta:leaked,truthClass:(b+leaked)%4};
  });
  const badPublicOffsets=publicB2OffsetAudit(offsetMutant);
  display(checks,'old parity-leaking allocation rejected even though residuals unchanged',!badPublicOffsets.ok&&badPublicOffsets.forwardConditionalSupports.every(x=>x===1));
  const changed=clone(b1);changed[1].suffixTokenIds[0]++;display(checks,'nonidentical tokenizer IDs rejected',!validateB1Fixtures(changed,v1).ok);
  const changedPower=clone(b1);const realInput=perArm.POWER.get(key(b1[1]));
  const controlWithTokenChange={...realInput,prefixIds:realInput.prefixIds.slice()};
  controlWithTokenChange.prefixIds[controlWithTokenChange.prefixIds.length-2]=32;
  changedPower[1].controlInputKey=effectiveInput(controlWithTokenChange);
  display(checks,'nonidentical full control-key rejected',!validateB1Fixtures(changedPower,v1).ok);
  for(const [field,val] of Object.entries({attention:'ALTERED',position:'ALTERED',gate:'ALTERED'})){
    display(checks,'effective input includes '+field,effectiveInput({...realInput,context:{...structuredContext,[field]:val}})!==realInput.inputKey);
  }
  display(checks,'renaming a physical event does not change the exact input key',effectiveInput({...realInput,eventId:'irrelevant-different-event'})===realInput.inputKey);
  const fake=clone(rows);fake[0].truthLetter=fake[0].truthLetter==='A'?'B':'A';display(checks,'predictions cannot replace the pre-output truth ledger',!seal.check(fake));
  const ideal=b1.map(x=>({...x,legal:true,answerLetter:seal.truthFor(key(x)).truthLetter})),missing=scoreQueryAuditMotherRoots(b1,ideal.slice(1));
  display(checks,'omitted answer stays in frozen denominator',missing.nRoots===64&&missing.nQueries===384&&missing.strictRoots===63);
  display(checks,'all three arm registries preserve physical event counts',armNames.every(k=>preIdsByEvent[k].size===pages.length));
  const syntheticFrames=b1.map(x=>({arm:'FULL',queryId:key(x),receiptUsable:true,legal:true,letter:seal.truthFor(key(x)).truthLetter}));
  const syntheticPacket={receiptIntegrity:true,receiptStatus:'RECEIPTS_CONSISTENT',frames:syntheticFrames};
  const syntheticClaims=evaluateNativeB1Claims(syntheticPacket,b1);
  display(checks,'synthetic developer frame scoring requires both affected and unaffected correctness',
    syntheticClaims.strictRoots===64&&syntheticClaims.affectedCorrect===128&&syntheticClaims.unaffectedCorrectStable===128&&!syntheticClaims.nativeGatePass);
  const damaged=clone(syntheticPacket);
  const fault=b1.find(x=>x.edgeIndex===1&&x.pageId==='flip0');
  const bad=damaged.frames.find(x=>x.queryId===key(fault));
  bad.letter=bad.letter==='A'?'B':'A';
  const damagedClaims=evaluateNativeB1Claims(damaged,b1);
  display(checks,'wrong unaffected edge fails mother root despite correctly flipping target edge',
    damagedClaims.strictRoots===63&&damagedClaims.affectedCorrect===128&&damagedClaims.unaffectedCorrectStable===127);
  display(checks,'query audit regression',runQueryAuditSelfTest().passed>=26);
  const actualKnown=new Set(token.specialIds);
  for(const t of token.rows){for(const id of t.prefixIds)actualKnown.add(id);for(const id of t.suffixIds)actualKnown.add(id);for(const id of Object.values(t.choices))actualKnown.add(id);}
  for(const k of Object.keys(frameProbes))frameProbes[k].forEach((id,i)=>{if(token.decoded[k].known[i])actualKnown.add(id);});
  const tokenizerBoundaryAdapter={
    modelId:'Qwen/Qwen2.5-0.5B',revision:'060db6499f32faf8b98477b0a26969ef7d8b9987',
    eosIds:[token.officialEos],specialIds:token.specialIds,
    isKnownId:id=>actualKnown.has(id),
    decode:ids=>{
      for(const [k,value] of Object.entries(frameProbes))if(json(value)===json(ids)&&token.decoded[k].raw!==null)return token.decoded[k].raw;
      throw new Error('No preverified actual decoding for this CPU-only synthetic probe');
    }
  };
  requireOK(typeof receipt.parseNativeFrame==='function','Production receipt framing not linked');
  const framingTests=[
    [[32,token.officialEos],'EOS',true],
    [[32],'CAP',false],
    [[32,token.chatMLStop],'EOS',false],
    [[32,token.officialEos,token.officialEos],'EOS',false],
    [[151644,32,token.officialEos],'EOS',false],
    [[32,32,token.officialEos],'EOS',false],
    [[999999999,token.officialEos],'EOS',false]
  ];
  framingTests.forEach(([tokenIds,stopReason,accepted],i)=>{
    const result=receipt.parseNativeFrame({tokenIds,stopReason},tokenizerBoundaryAdapter,['A','B'],{maxNewTokens:5});
    display(checks,'actual tokenizer synthetic raw-frame probe '+i,Boolean(result.legal??result.valid??result.ok)===accepted);
  });
  requireOK(checks.every(x=>x.pass),'model-off regression failed '+json(checks));
  const runtimePlan={runId:'stage18-cpu-development-only',modelId:tokenizerBoundaryAdapter.modelId,
    modelRevision:tokenizerBoundaryAdapter.revision,frameMode:'QWEN25_NO_THINKING',maxNewTokens:5,parents:[]};
  const byArmEvent=new Map();
  for(const arm of armNames)for(const x of perArm[arm].values()){
    const k=json([arm,x.eventId]);
    if(!byArmEvent.has(k))byArmEvent.set(k,[]);
    byArmEvent.get(k).push(x);
  }
  for(const arm of armNames)for(const {root,page,eventId} of pages){
    const renders=byArmEvent.get(json([arm,eventId]));
    requireOK(renders?.length>0,'missing parent reference in runtime plan');
    const prefixIds=renders[0].prefixIds;
    // A planned identity is not evidence of an executed prefill. The plan stays private.
    const pageReceipt=hash(json([root.rootId,page.pageId,rawDigests.get(page.pageReceipt)]));
    runtimePlan.parents.push({rootId:root.rootId,pageId:page.pageId,arm,pageReceipt,operatorReceipt:hash(json(prefixIds)),prefixIds,
      queries:renders.map(x=>({queryId:x.id,suffixIds:x.suffixIds,options:sourceProjection.get(x.id).options,truthClass:seal.truthFor(x.id).truthClass}))});
  }
  const nativeStatus=cacheOff(runtimePlan,tokenizerBoundaryAdapter);
  requireOK(nativeStatus.runtimeStatus==='CACHE_AND_NATIVE_FRAME_NOT_RUN'&&nativeStatus.nativeGatePass===false,'Model-off preflight must not authorize native evaluation');
  return {status:'CPU_INTERFACE_PASS_MODEL_GATE_CLOSED',scope:'synthetic B1/B2 structured tokenizer-only candidate; no Qwen forward, continuous embeddings, fitted model, or real recording',
    officialTokenizerRevision:'060db6499f32faf8b98477b0a26969ef7d8b9987',assets:token.assets,officialEos:token.officialEos,chatMLStopNotAcceptedAsBaseEOS:token.chatMLStop,
    perArmQueries:rows.length,tokenizedTotal:toTokenize.length,physicalPages:pages.length,rawOracleVsActualQuantizedRows:cleanQuantizedAgreement,
    denoms:{B1:[a.nRoots,b1.length],B2:[b.nRoots,b2.length],independentB2PhysicalWitnesses:b.physicalWitnessRows},
    sourceTruthSealedAndChecked:true,completeEffectiveInputControlKeys:true,oracleSummary:oracle.checks,publicOffsetAudit,badPublicOffsets,checks,
    receiptAudit:(()=>{const h=receipt.runNativeReceiptDevFixtures();return {cases:h.cases.length,assertions:h.assertions};})(),
    nativeCausalClaims:evaluateNativeB1Claims(nativeStatus,rows),
    cacheAndNativeFrame:{runtimeStatus:nativeStatus.runtimeStatus,receiptStatus:nativeStatus.receiptStatus,nativeGatePass:false,actualModelCalls:0,plannedParentEvents:runtimePlan.parents.length}};
}
if(process.argv[1]===fileURLToPath(import.meta.url)){
  try{
    if(process.argv.length!==3)throw new Error('Usage: node preflight.mjs /path/to/base-Qwen2.5-0.5B-tokenizer-assets');
    const seedText=process.env.STAGE18_DEV_SEED??'';
    requireOK(/^([0-9]{1,10})$/.test(seedText),'Set STAGE18_DEV_SEED to a locally selected uint32');
    console.log(json(runStage18Preflight(process.argv[2],Number(seedText))));
  }catch(e){console.error(e.message);process.exitCode=2;}
}
