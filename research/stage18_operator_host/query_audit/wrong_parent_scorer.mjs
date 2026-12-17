/*
Stage 18 B1 wrong-parent receipt scorer, offline pure ESM, no dependencies.
Production sees two distinct directed late questions on each of base, flip0 and
flip1. The caller fixes topology to star3 (default) or disjoint4; the fixture
cannot change the gate. This checks reported seals, child IDs and question IDs; it
cannot itself establish GPU cache-byte content, timing or process isolation.
This is a FULL-only intervention scorer, not a POWER or NULL scorer. Supply
content seals excluding IDs/cursors unrelated to physical state; different full
counterfactuals may not claim the same complete cache-state content seal.
No hidden reasoning transcript is accepted: rawFinal is only the untouched
post-framing final segment, and decodeStatus records the upstream strict decoder.
*/
const PAGES = Object.freeze(["base","flip0","flip1"]);
const EDGES = Object.freeze(["e0","e1"]);
const SIGNS = Object.freeze(["POS","NEG"]);
const OPPOSITE = Object.freeze({POS:"NEG",NEG:"POS"});
const FRAMING = new Set(["THINK_CAP","ANSWER_CAP","EOS_BEFORE_CLOSE","INVALID_FRAMING"]);
const own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
const record=o=>o!==null&&typeof o==="object"&&!Array.isArray(o);
const id=s=>typeof s==="string"&&s.length>0&&s===s.trim();
const slot=x=>Number.isInteger(x)&&x>=0&&x<=3;
const key=(p,e)=>p+":"+e;
function sameArray(a,b){return a.length===b.length&&a.every((x,i)=>x===b[i]);}
function validIds(a){
  if(!Array.isArray(a)||a.length===0)return false;
  for(let i=0;i<a.length;i++)if(!own(a,i)||!Number.isSafeInteger(a[i])||a[i]<0)return false;
  return true;
}
function validOptions(o){
  return record(o)&&Object.keys(o).length===2&&own(o,"A")&&own(o,"B")&&
    SIGNS.includes(o.A)&&SIGNS.includes(o.B)&&o.A!==o.B;
}
function trimAscii(x){
  let i=0,j=x.length;
  while(i<j&&" \t\r\n".includes(x[i]))i++;
  while(j>i&&" \t\r\n".includes(x[j-1]))j--;
  return x.slice(i,j);
}
function parseWrongParentRaw(response, options){
  const rawFinal=typeof response?.rawFinal==="string"?response.rawFinal:null;
  const base={valid:false,rawFinal,letter:null,sign:null};
  const fail=parseStatus=>({...base,parseStatus});
  if(!validOptions(options))return fail("INVALID_OPTIONS");
  if(!record(response))return fail("MISSING_RESPONSE");
  if(FRAMING.has(response.decodeStatus))return fail(response.decodeStatus);
  if(response.decodeStatus!=="READY")return fail("INVALID_DECODE_RECEIPT");
  if(response.stopReason!=="EOS")return fail("MISSING_EOS");
  if(rawFinal===null)return fail("RAW_NOT_STRING");
  const letter=trimAscii(rawFinal);
  if(letter.length!==1||!own(options,letter))return fail("INVALID_RAW_FORMAT");
  return {valid:true,parseStatus:"VALID",rawFinal,letter,sign:options[letter]};
}
function suffixMode(group,allowDevSuffixText){
  if(group.every(r=>validIds(r.suffixIds))){
    return group.every(r=>sameArray(r.suffixIds,group[0].suffixIds))?"TOKEN_IDS":null;
  }
  if(allowDevSuffixText&&group.every(r=>!own(r,"suffixIds")&&typeof r.suffix==="string"&&r.suffix.length>0)
     &&group.every(r=>r.suffix===group[0].suffix))return "DEV_TEXT_ONLY";
  return null;
}
function scoreWrongParent(fixture,{allowDevSuffixText=false,topology="star3"}={}){
  const validTopology=topology==="star3"||topology==="disjoint4";
  const contractErrors=[];
  const fail=(reason,where="root")=>contractErrors.push({reason,where});
  const all=record(fixture)?fixture:{};
  const parents=Array.isArray(all.parents)?all.parents:[];
  const rows=Array.isArray(all.rows)?all.rows:[];
  const parentByPage=new Map(), parentIds=new Set(), pageReceipts=new Set(), rowByKey=new Map(), childIds=new Set(), fullStateSeals=new Set();
  if(!validTopology)fail("INVALID_TOPOLOGY");
  if(!id(all.rootId))fail("INVALID_ROOT_ID");
  if(parents.length!==PAGES.length)fail("PARENT_COUNT");
  if(rows.length!==PAGES.length*EDGES.length)fail("ROW_COUNT");
  for(const p of parents){
    if(!record(p)||!PAGES.includes(p.pageId)){fail("INVALID_PARENT_PAGE");continue;}
    const where=p.pageId;
    if(parentByPage.has(where)){fail("DUPLICATE_PARENT_PAGE",where);continue;}
    parentByPage.set(where,p);
    if(!id(p.parentId)||parentIds.has(p.parentId))fail("INVALID_OR_REUSED_PARENT_ID",where);
    else parentIds.add(p.parentId);
    if(!id(p.pageReceipt)||pageReceipts.has(p.pageReceipt))fail("INVALID_OR_REUSED_PHYSICAL_PAGE_RECEIPT",where);
    else pageReceipts.add(p.pageReceipt);
    if(p.prefillCount!==1)fail("NOT_EXACTLY_ONE_PREFILL",where);
    if(!id(p.sealBefore)||p.sealBefore!==p.sealAfter)fail("MISSING_OR_CHANGED_PARENT_SEAL",where);
    else if(fullStateSeals.has(p.sealBefore))fail("ALIASED_FULL_STATE_SEAL",where);
    else fullStateSeals.add(p.sealBefore);
  }
  for(const r of rows){
    if(!record(r)||!PAGES.includes(r.pageId)||!EDGES.includes(r.edgeId)){fail("INVALID_ROW_KEY");continue;}
    const where=key(r.pageId,r.edgeId);
    if(rowByKey.has(where)){fail("DUPLICATE_ROW",where);continue;}
    rowByKey.set(where,r);
    if(r.rootId!==all.rootId)fail("WRONG_ROOT",where);
    if(!slot(r.source)||!slot(r.target)||r.source===r.target)fail("INVALID_EDGE",where);
    if(!validOptions(r.options))fail("INVALID_OPTIONS",where);
    if(!SIGNS.includes(r.truthClass))fail("INVALID_TRUTH",where);
    if((r.truthLetter!=="A"&&r.truthLetter!=="B")||!validOptions(r.options)||r.options[r.truthLetter]!==r.truthClass)fail("TRUTH_LETTER_MISMATCH",where);
    const p=parentByPage.get(r.pageId);
    if(!p||!id(r.parentId)||r.parentId!==p.parentId)fail("WRONG_PARENT",where);
    if(!p||!id(r.parentSealBefore)||r.parentSealBefore!==p.sealBefore||r.parentSealAfter!==p.sealAfter
       ||r.parentSealBefore!==r.parentSealAfter)fail("WRONG_OR_CHANGED_CHILD_REPORTED_PARENT_SEAL",where);
    if(!id(r.childId)||childIds.has(r.childId)||parentIds.has(r.childId))fail("INVALID_OR_REUSED_CHILD_ID",where);
    else childIds.add(r.childId);
  }
  const suffixIdentities={};
  for(let i=0;i<EDGES.length;i++){
    const edge=EDGES[i], group=PAGES.map(p=>rowByKey.get(key(p,edge)));
    if(group.some(r=>!r)){fail("MISSING_EDGE_PAGE",edge);continue;}
    const [base,flip0,flip1]=group;
    if(group.some(r=>r.source!==base.source||r.target!==base.target))fail("UNSTABLE_DIRECTED_EDGE",edge);
    if(!validOptions(base.options)||group.some(r=>!validOptions(r.options)||r.options.A!==base.options.A||r.options.B!==base.options.B))
      fail("UNSTABLE_OPTION_MAP",edge);
    const identity=suffixMode(group,allowDevSuffixText);
    if(identity===null)fail("MISSING_OR_UNSTABLE_SUFFIX",edge);
    else suffixIdentities[edge]=identity;
    const affected=i===0?flip0:flip1, unaffected=i===0?flip1:flip0;
    if(affected.truthClass!==OPPOSITE[base.truthClass]||unaffected.truthClass!==base.truthClass)
      fail("WRONG_COUNTERFACTUAL_TRUTH_PATTERN",edge);
  }
  const e0=rowByKey.get("base:e0"), e1=rowByKey.get("base:e1");
  if(e0&&e1){
    const first=new Set([e0.source,e0.target]);
    const shared=[e1.source,e1.target].filter(s=>first.has(s)).length;
    const distinct=new Set([e0.source,e0.target,e1.source,e1.target]).size;
    if(topology==="star3"&&(shared!==1||distinct!==3))fail("EDGES_DO_NOT_HAVE_ONE_COMMON_ANCHOR");
    if(topology==="disjoint4"&&(shared!==0||distinct!==4))fail("EDGES_ARE_NOT_TWO_DISJOINT_PAIRS");
    if((suffixIdentities.e0==="TOKEN_IDS"&&suffixIdentities.e1==="TOKEN_IDS"&&sameArray(e0.suffixIds,e1.suffixIds))
      ||(suffixIdentities.e0==="DEV_TEXT_ONLY"&&suffixIdentities.e1==="DEV_TEXT_ONLY"&&e0.suffix===e1.suffix))
      fail("TWO_EDGES_HAVE_IDENTICAL_SUFFIX");
  }
  if(suffixIdentities.e0&&suffixIdentities.e1&&suffixIdentities.e0!==suffixIdentities.e1)fail("MIXED_SUFFIX_EVIDENCE_MODES");
  const results=[];
  const parsedByKey=new Map();
  for(const p of PAGES)for(const e of EDGES){
    const where=key(p,e),r=rowByKey.get(where);
    if(!r)continue;
    const parsed=parseWrongParentRaw(r.response,r.options);
    const correct=parsed.valid&&parsed.sign===r.truthClass;
    const result={rootId:all.rootId,pageId:p,edgeId:e,truthClass:r.truthClass,parentId:r.parentId,
      childId:r.childId, ...parsed,correct, resultStatus:!parsed.valid?parsed.parseStatus:correct?"CORRECT":"WRONG_LEGAL"};
    results.push(result);
    parsedByKey.set(where,result);
  }
  const pairChecks=EDGES.map((edge,i)=>{
    const base=parsedByKey.get(key("base",edge)), aff=parsedByKey.get(key("flip"+i,edge)),
      unaff=parsedByKey.get(key("flip"+(1-i),edge));
    const mereAffectedFlip=Boolean(base?.valid&&aff?.valid&&base.sign!==aff.sign);
    const orientation = !base?.valid || !aff?.valid ? "INVALID" : !mereAffectedFlip ? "CONSTANT" : base.correct && aff.correct ? "TRUE_FLIP" : "REVERSE";
    return {edgeId:edge,orientation,baselineCorrect:Boolean(base?.correct),
      affectedCorrectFlip:Boolean(base?.correct&&aff?.correct&&mereAffectedFlip),
      unaffectedCorrectStable:Boolean(base?.correct&&unaff?.correct&&base.sign===unaff.sign),
      mereAffectedFlip};
  });
  const contractOK=contractErrors.length===0;
  const strict=contractOK&&pairChecks.every(p=>p.baselineCorrect&&p.affectedCorrectFlip&&p.unaffectedCorrectStable);
  const productionReceipt=contractOK&&EDGES.every(e=>suffixIdentities[e]==="TOKEN_IDS");
  return {rootId:id(all.rootId)?all.rootId:null,topology:validTopology?topology:null,
    status:!contractOK?"INVALID_RECEIPT":strict?(productionReceipt?"PASS":"DEV_PASS"):"FAIL",
    contractOK,strict,productionReceipt,productionPass:strict&&productionReceipt,contractErrors,suffixIdentities,
    score:{baselineCorrect:pairChecks.filter(p=>p.baselineCorrect).length,
      affectedCorrectFlips:pairChecks.filter(p=>p.affectedCorrectFlip).length,
      unaffectedCorrectStabilities:pairChecks.filter(p=>p.unaffectedCorrectStable).length,
      legalRows:results.filter(r=>r.valid).length, correctRows:results.filter(r=>r.correct).length},
    pairChecks,results};
}
function makeWrongParentDevFixture(){
  const rootId="dev-wrong-parent-root",parents=PAGES.map(p=>({pageId:p,parentId:"parent-"+p,
    pageReceipt:"physical-page-"+p,prefillCount:1,sealBefore:"seal-"+p,sealAfter:"seal-"+p}));
  const rows=parents.flatMap((p,i)=>EDGES.map((edgeId,j)=>{
    const base=j===0?"POS":"NEG", truthClass=(i===j+1?OPPOSITE[base]:base),
      options=j===0?{A:"POS",B:"NEG"}:{A:"NEG",B:"POS"};
    const truthLetter=options.A===truthClass?"A":"B";
    return {rootId,pageId:p.pageId,edgeId,source:j===0?0:2,target:j===0?1:0,options,
      suffixIds:[61,140+j,700],suffix:"fixture exact question "+edgeId,
      truthClass,truthLetter,parentId:p.parentId,childId:"child-"+p.pageId+"-"+edgeId,
      parentSealBefore:p.sealBefore,parentSealAfter:p.sealAfter,
      response:{decodeStatus:"READY",stopReason:"EOS",rawFinal:"\n"+truthLetter+" \t"}};
  }));
  return {rootId,parents,rows};
}
function runWrongParentDevFixtures(){
  let assertions=0; const cases=[];
  const check=(ok,name)=>{assertions++;if(!ok)throw new Error(name);};
  const ready=rawFinal=>({decodeStatus:"READY",stopReason:"EOS",rawFinal});
  const pick=(r,sign)=>r.options.A===sign?"A":"B";
  const test=(name,mutate,assert,opt)=>{
    const f=makeWrongParentDevFixture();
    mutate(f);
    const before=JSON.stringify(f);
    const result=scoreWrongParent(f,opt);
    check(assert(result),name);check(JSON.stringify(f)===before,name+" (input immutable)");
    cases.push({name,status:result.status});
  };
  test("both late edges on the same immutable parent",()=>{},
    r=>r.productionPass&&r.score.correctRows===6&&r.score.affectedCorrectFlips===2&&r.score.unaffectedCorrectStabilities===2);
  const makeDisjoint=f=>f.rows.filter(r=>r.edgeId==="e1").forEach(r=>{
    r.source=2;r.target=3;r.suffixIds=[61,43,20];r.suffix="fixture late edge S2 to S3";
  });
  test("two genuinely disjoint late pairs under explicit engineering topology",makeDisjoint,
    r=>r.productionPass&&r.topology==="disjoint4",{topology:"disjoint4"});
  test("default star topology rejects disjoint late pairs",makeDisjoint,
    r=>r.status==="INVALID_RECEIPT"&&r.contractErrors.some(x=>x.reason==="EDGES_DO_NOT_HAVE_ONE_COMMON_ANCHOR"));
  test("disjoint topology rejects overlapping late pairs",()=>{},
    r=>r.status==="INVALID_RECEIPT"&&r.contractErrors.some(x=>x.reason==="EDGES_ARE_NOT_TWO_DISJOINT_PAIRS"),
    {topology:"disjoint4"});
  test("topology typo does not silently default",()=>{},
    r=>r.status==="INVALID_RECEIPT"&&r.contractErrors.some(x=>x.reason==="INVALID_TOPOLOGY"),{topology:"disjoint"});
  test("constant semantic response",f=>f.rows.forEach(r=>r.response=ready(pick(r,"POS"))),
    r=>r.status==="FAIL"&&r.score.affectedCorrectFlips===0);
  test("first option bias",f=>f.rows.forEach(r=>r.response=ready("A")),
    r=>r.status==="FAIL"&&r.score.legalRows===6&&r.score.affectedCorrectFlips===0);
  test("stale original answers under a changed parent",f=>f.rows.forEach(r=>r.response=ready(pick(r,r.edgeId==="e0"?"POS":"NEG"))),
    r=>r.status==="FAIL"&&r.score.baselineCorrect===2&&r.score.affectedCorrectFlips===0);
  test("wrong parent receipt even if answer correct",f=>f.rows[2].parentId=f.parents[0].parentId,
    r=>r.status==="INVALID_RECEIPT"&&r.contractErrors.some(x=>x.reason==="WRONG_PARENT"));
  test("invalid raw HTML-like framing",f=>f.rows[2].response=ready("<think></think>B"),
    r=>r.status==="FAIL"&&r.results[2].resultStatus==="INVALID_RAW_FORMAT"&&r.results[2].rawFinal==="<think></think>B");
  test("Unicode separators are not permitted outer whitespace",f=>f.rows[0].response=ready("A\u2028"),
    r=>r.status==="FAIL"&&r.results[0].resultStatus==="INVALID_RAW_FORMAT");
  test("missing natural EOS",f=>f.rows[1].response.stopReason="CAP",
    r=>r.status==="FAIL"&&r.results[1].resultStatus==="MISSING_EOS");
  test("truncated thought cannot contribute a legal final letter",f=>f.rows[0].response.decodeStatus="THINK_CAP",
    r=>r.status==="FAIL"&&r.results[0].resultStatus==="THINK_CAP");
  test("legally wrong reversed predictions fool a change-only statistic",f=>f.rows.forEach(r=>r.response=ready(pick(r,OPPOSITE[r.truthClass]))),
    r=>r.status==="FAIL"&&r.score.baselineCorrect===0&&r.pairChecks.every(x=>x.mereAffectedFlip));
  test("correct conjugate direction reversal has the opposite semantic sign",f=>f.rows.filter(r=>r.edgeId==="e0").forEach(r=>{
    [r.source,r.target]=[r.target,r.source];r.truthClass=OPPOSITE[r.truthClass];
    r.truthLetter=pick(r,r.truthClass);r.response=ready(r.truthLetter);r.suffixIds=[61,901,19];
  }),r=>r.productionPass);
  test("correct affected responses cannot hide corruption on the unaffected edge",f=>{
    const row=f.rows.find(r=>r.pageId==="flip0"&&r.edgeId==="e1");
    row.response=ready(pick(row,OPPOSITE[row.truthClass]));
  },r=>r.status==="FAIL"&&r.score.affectedCorrectFlips===2&&r.score.unaffectedCorrectStabilities===1);
  test("same child cannot answer both late edges",f=>f.rows[1].childId=f.rows[0].childId,
    r=>r.status==="INVALID_RECEIPT"&&r.contractErrors.some(x=>x.reason==="INVALID_OR_REUSED_CHILD_ID"));
  test("post-child parent fingerprint changed",f=>f.rows[1].parentSealAfter="mutated",
    r=>r.status==="INVALID_RECEIPT"&&r.contractErrors.some(x=>x.reason==="WRONG_OR_CHANGED_CHILD_REPORTED_PARENT_SEAL"));
  test("second prefill forbidden",f=>f.parents[0].prefillCount=2,
    r=>r.status==="INVALID_RECEIPT"&&r.contractErrors.some(x=>x.reason==="NOT_EXACTLY_ONE_PREFILL"));
  test("per-page option redraw rejected even when each response matches",f=>{
    const row=f.rows[2];row.options={A:"NEG",B:"POS"};
    row.truthLetter=pick(row,row.truthClass);row.response=ready(row.truthLetter);
  },r=>r.status==="INVALID_RECEIPT"&&r.contractErrors.some(x=>x.reason==="UNSTABLE_OPTION_MAP"));
  test("token suffix not compared by string coercion",f=>f.rows[2].suffixIds[0]="61",
    r=>r.status==="INVALID_RECEIPT"&&r.contractErrors.some(x=>x.reason==="MISSING_OR_UNSTABLE_SUFFIX"),
    {allowDevSuffixText:true});
  const leaveTexts=f=>f.rows.forEach(r=>delete r.suffixIds);
  test("text fallback forbidden by default",leaveTexts,r=>r.status==="INVALID_RECEIPT");
  test("explicit fallback remains dev-only",leaveTexts,r=>r.status==="DEV_PASS"&&r.strict&&!r.productionPass,
    {allowDevSuffixText:true});
  test("optional-looking malformed truth letter is not coercible",f=>f.rows[0].truthLetter=[f.rows[0].truthLetter],
    r=>r.status==="INVALID_RECEIPT"&&r.contractErrors.some(e=>e.reason==="TRUTH_LETTER_MISMATCH"));
  test("same content seal for contradictory full parents is not a cache receipt",f=>{
    const p=f.parents[1];p.sealBefore=p.sealAfter=f.parents[0].sealBefore;
    for(const row of f.rows.filter(r=>r.pageId===p.pageId))row.parentSealBefore=row.parentSealAfter=p.sealBefore;
  },r=>r.status==="INVALID_RECEIPT"&&r.contractErrors.some(e=>e.reason==="ALIASED_FULL_STATE_SEAL"));
  return {assertions,cases};
}

export { parseWrongParentRaw, scoreWrongParent, makeWrongParentDevFixture, runWrongParentDevFixtures };
