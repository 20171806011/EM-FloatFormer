// API: createNativeRuntimeAuditor(plan, tokenizerAdapter).auditReceipts(null)
// validates the live plan and reports NO_RECEIPTS/NOT_RUN without supplying a model.
// To audit supplied traces, pass {parents,children} from the trusted runtime.
// Parent and child field lists below are the exact accepted schemas. Hashes are
// evidence supplied by that runtime, not recomputed or authenticated here.
// Configured maxNewTokens includes emitted EOS; EOS is not a synthetic finalizer.



/*
Pure, no-model Stage 18 framing and provenance receipt verifier.
The trusted caller freezes a plan independent of all model outputs, and supplies
metadata and decode from the pinned tokenizer. Raw tokenIds include emitted EOS.
This module does NOT create/cache/fork tensors and does not run the tokenizer or
model on its own. Synthetic/externally supplied receipts do not pass a runtime gate.
*/
const MODEL_ID="Qwen/Qwen2.5-0.5B";
const MODEL_REVISION="060db6499f32faf8b98477b0a26969ef7d8b9987";
const MODEL_EOS_ID=151643;
const CHATML_RESERVED_IDS=[151644,151645];
const RUNTIME_STATUS="CACHE_AND_NATIVE_FRAME_NOT_RUN";
const ARMS=["FULL","POWER","NULL"], CHOICES="ABCDE";
const parentFields=["eventId","eventIndex","runId","modelRevision","rootId","pageId","arm","parentId",
  "pageReceipt","operatorReceipt","prefixIds","prefillCount","sealBefore","sealAfter"];
const childFields=["eventId","eventIndex","runId","modelRevision","rootId","pageId","arm","queryId","parentId",
  "parentEventId","childId","suffixIds","forkMethod","parentSealBefore","parentSealAfter","startCursor",
  "decodeStartCursor","prefixReplayTokens","frame"];
const sealFields=["kvDigest","seqLen","cursor","attentionLen","layout"];
const frameFields=["tokenIds","stopReason"];
const rec=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
const own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
function key(...a){return JSON.stringify(a);}
function str(s){return typeof s==="string"&&s.length>0&&s===s.trim();}
function hash(s){return typeof s==="string"&&/^[0-9a-f]{64}$/.test(s);}
function natural(i){return Number.isSafeInteger(i)&&i>=0;}
function finiteArray(a,accept,nMin=1){
  if(!Array.isArray(a)||a.length<nMin)return false;
  for(let i=0;i<a.length;i++)if(!own(a,i)||!accept(a[i]))return false;
  return true;
}
function exactKeys(o,keys){return rec(o)&&Object.keys(o).length===keys.length&&keys.every(k=>own(o,k));}
function equalArray(a,b){return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((x,i)=>x===b[i]);}
function validOptions(o){
  if(!rec(o))return false;
  const ks=Object.keys(o).sort();
  if(ks.length<2||ks.length>5||ks.join("")!==CHOICES.slice(0,ks.length))return false;
  const vs=ks.map(k=>o[k]);
  const typed=vs.every(str)||(vs.length===4&&vs.every(v=>Number.isInteger(v)&&v>=0&&v<=3));
  return typed&&new Set(vs).size===vs.length;
}
function validAlphabet(xs){
  return finiteArray(xs,x=>typeof x==="string"&&x.length===1&&CHOICES.includes(x),2)&&new Set(xs).size===xs.length;
}
function trimAscii(s){
  let i=0,j=s.length;
  while(i<j&&" \n\t\r".includes(s[i]))i++;
  while(j>i&&" \n\t\r".includes(s[j-1]))j--;
  return s.slice(i,j);
}
function validateTokenizer(adapter){
  if(!rec(adapter)||adapter.modelId!==MODEL_ID||adapter.revision!==MODEL_REVISION)throw new TypeError("PINNED_QWEN25_TOKENIZER_REQUIRED");
  if(!finiteArray(adapter.eosIds,natural)||!finiteArray(adapter.specialIds,natural)||
     typeof adapter.isKnownId!=="function"||typeof adapter.decode!=="function")throw new TypeError("TOKENIZER_ADAPTER_SCHEMA");
  const known=adapter.isKnownId.bind(adapter),decode=adapter.decode.bind(adapter);
  const eos=new Set(adapter.eosIds),special=new Set(adapter.specialIds);
  if(adapter.eosIds.length!==1||!eos.has(MODEL_EOS_ID)||special.size!==adapter.specialIds.length||
     !special.has(MODEL_EOS_ID)||CHATML_RESERVED_IDS.some(x=>!special.has(x))||
     [...special].some(x=>known(x)!==true))throw new TypeError("TOKENIZER_SPECIAL_REGISTRY");
  return {revision:adapter.revision,known,decode,eos,special};
}
function validCap(n){return Number.isSafeInteger(n)&&n>=2&&n<=64;}
function parseCore(frame,lex,letters,maxNewTokens){
  const fail=(status,rawTokenCount=0)=>({legal:false,status,letter:null,rawTokenCount});
  if(!exactKeys(frame,frameFields))return fail("INVALID_RAW_FRAME_RECORD");
  if(!finiteArray(frame.tokenIds,natural,0))return fail("INVALID_RAW_TOKEN_IDS");
  const ids=frame.tokenIds,n=ids.length;
  if(n>maxNewTokens)return fail("OUTPUT_TOKEN_BUDGET_EXCEEDED",n);
  if(frame.stopReason==="CAP")return fail("CAP_REACHED_NO_NATURAL_EOS",n);
  if(frame.stopReason!=="EOS")return fail("INVALID_OR_MISSING_STOP_REASON",n);
  try{
    if(ids.some(x=>lex.known(x)!==true))return fail("UNKNOWN_TOKEN_ID",n);
  }catch{return fail("TOKENIZER_ADAPTER_ERROR",n);}
  if(n<2||!lex.eos.has(ids[n-1]))return fail("MISSING_TERMINAL_EOS",n);
  const content=ids.slice(0,-1);
  if(content.some(x=>lex.eos.has(x)))return fail("EOS_BEFORE_FRAME_END",n);
  if(content.some(x=>lex.special.has(x)))return fail("UNEXPECTED_SPECIAL_TOKEN",n);
  let decoded;
  try{
    decoded=lex.decode(content.slice(),{skipSpecialTokens:false,cleanUpTokenizationSpaces:false});
  }catch{return fail("TOKENIZER_ADAPTER_ERROR",n);}
  if(typeof decoded!=="string")return fail("TOKENIZER_ADAPTER_ERROR",n);
  if(/<\/?think\b/i.test(decoded))return {...fail("THINK_MARKUP_FORBIDDEN",n),rawFinal:decoded};
  const letter=trimAscii(decoded);
  if(letter.length!==1||!letters.includes(letter))return {...fail("INVALID_FINAL_LETTER",n),rawFinal:decoded};
  return {legal:true,status:"LEGAL_FRAME",letter,rawTokenCount:n,rawFinal:decoded};
}
function parseNativeFrame(frame,adapter,letters,{maxNewTokens=5}={}){
  if(!validAlphabet(letters)||!validCap(maxNewTokens))throw new TypeError("INVALID_FRAME_POLICY");
  return parseCore(frame,validateTokenizer(adapter),letters.slice(),maxNewTokens);
}
function checkedSequence(ids,lex){
  return finiteArray(ids,x=>natural(x)&&lex.known(x)===true);
}
function validateSeal(s,seqLen){
  return exactKeys(s,sealFields)&&hash(s.kvDigest)&&s.layout==="ATTENTION_ONLY"&&
    s.seqLen===seqLen&&s.cursor===seqLen&&s.attentionLen===seqLen;
}
function sameSeal(a,b){return exactKeys(a,sealFields)&&exactKeys(b,sealFields)&&sealFields.every(k=>a[k]===b[k]);}
function compilePlan(provided,lex){
  if(!rec(provided)||!str(provided.runId)||provided.modelId!==MODEL_ID||
     provided.modelRevision!==lex.revision||provided.frameMode!=="QWEN25_NO_THINKING"||
     !validCap(provided.maxNewTokens)||!finiteArray(provided.parents,rec))throw new TypeError("NATIVE_PLAN_SCHEMA");
  const parentPlan=new Map(),queryPlan=new Map(),pageTwins=new Map(),queryTwins=new Map();
  for(const p of provided.parents){
    if(!str(p.rootId)||!str(p.pageId)||!ARMS.includes(p.arm)||!hash(p.pageReceipt)||
       !hash(p.operatorReceipt)||!checkedSequence(p.prefixIds,lex)||!finiteArray(p.queries,rec))
      throw new TypeError("NATIVE_PLAN_PARENT_SCHEMA");
    const pk=key(p.rootId,p.pageId,p.arm),cross=key(p.rootId,p.pageId);
    if(parentPlan.has(pk))throw new TypeError("DUPLICATE_PLANNED_PARENT");
    if(pageTwins.has(cross)&&pageTwins.get(cross)!==p.pageReceipt)throw new TypeError("CONTROL_OLD_PAGE_CHANGED");
    pageTwins.set(cross,p.pageReceipt);
    const canonical={rootId:p.rootId,pageId:p.pageId,arm:p.arm,pageReceipt:p.pageReceipt,
      operatorReceipt:p.operatorReceipt,prefixIds:p.prefixIds.slice(),queryKeys:new Set()};
    for(const q of p.queries){
      if(!str(q.queryId)||!checkedSequence(q.suffixIds,lex)||!validOptions(q.options)||
         !Object.values(q.options).includes(q.truthClass))throw new TypeError("NATIVE_PLAN_QUERY_SCHEMA");
      const qk=key(p.rootId,p.pageId,p.arm,q.queryId),qc=key(p.rootId,p.pageId,q.queryId);
      if(queryPlan.has(qk))throw new TypeError("DUPLICATE_PLANNED_QUERY");
      const item={queryId:q.queryId,pk,qk,suffixIds:q.suffixIds.slice(),
        options:Object.fromEntries(Object.keys(q.options).sort().map(k=>[k,q.options[k]])),truthClass:q.truthClass};
      const twin=queryTwins.get(qc);
      if(twin&&(!equalArray(twin.suffixIds,item.suffixIds)||twin.truthClass!==item.truthClass||
         !equalArray(Object.keys(twin.options),Object.keys(item.options))||
         Object.keys(twin.options).some(k=>twin.options[k]!==item.options[k])))
         throw new TypeError("CONTROL_QUERY_OR_TRUTH_CHANGED");
      queryTwins.set(qc,item);queryPlan.set(qk,item);canonical.queryKeys.add(qk);
    }
    parentPlan.set(pk,canonical);
  }
  for(const p of parentPlan.values()){
    const baseline=[...p.queryKeys].map(k=>queryPlan.get(k).queryId).sort();
    for(const arm of ARMS){
      const sibling=parentPlan.get(key(p.rootId,p.pageId,arm));
      if(!sibling)throw new TypeError("MANDATORY_CONTROL_ARM_MISSING");
      const siblingQueries=[...sibling.queryKeys].map(k=>queryPlan.get(k).queryId).sort();
      if(!equalArray(baseline,siblingQueries))throw new TypeError("CONTROL_QUERY_COVERAGE_CHANGED");
    }
  }
  return {runId:provided.runId,modelRevision:provided.modelRevision,maxNewTokens:provided.maxNewTokens,parentPlan,queryPlan};
}
function createNativeRuntimeAuditor(providedPlan,tokenizerAdapter){
  const lex=validateTokenizer(tokenizerAdapter), plan=compilePlan(providedPlan,lex);
  function auditReceipts(packet){
    const runtimeEvidence={runtimeStatus:RUNTIME_STATUS,nativeGatePass:false,actualModelCalls:0,
      scope:"receipt consistency only; source execution, cache storage, and model frames are not measured"};
    if(!rec(packet)||!Array.isArray(packet.parents)||!Array.isArray(packet.children))
      return {...runtimeEvidence,receiptStatus:"NO_RECEIPTS",receiptIntegrity:null,errors:[],frames:[],
        plannedParents:plan.parentPlan.size,plannedQueries:plan.queryPlan.size,legalFrames:0,correctFrames:0};
    const errors=[],seenParents=new Map(),seenChildren=new Map(),parentIds=new Set(),childIds=new Set();
    const eventIds=new Set(),eventIndices=new Set(),fullDigestBindings=new Map();
    const fail=(code,where)=>errors.push({code,where});
    function event(x,where){
      if(!str(x.eventId)||eventIds.has(x.eventId)||!natural(x.eventIndex)||eventIndices.has(x.eventIndex)){
        fail("DUPLICATE_OR_INVALID_EVENT_IDENTITY",where);return;
      }
      eventIds.add(x.eventId); eventIndices.add(x.eventIndex);
    }
    function session(x,where){
      if(x.runId!==plan.runId||x.modelRevision!==plan.modelRevision)fail("WRONG_RUN_OR_MODEL_REVISION",where);
    }
    for(const p of packet.parents){
      if(!exactKeys(p,parentFields)){fail("INVALID_PARENT_RECORD","parent");continue;}
      if(!str(p.rootId)||!str(p.pageId)||!ARMS.includes(p.arm)){fail("INVALID_PARENT_IDENTITY","parent");continue;}
      const pk=key(p.rootId,p.pageId,p.arm), expected=plan.parentPlan.get(pk);
      if(!expected||seenParents.has(pk)){fail("UNPLANNED_OR_DUPLICATE_PARENT",pk);continue;}
      seenParents.set(pk,p);
      event(p,pk);session(p,pk);
      if(!str(p.parentId)||parentIds.has(p.parentId))fail("PARENT_HANDLE_ALIAS",pk);
      else parentIds.add(p.parentId);
      if(p.pageReceipt!==expected.pageReceipt||p.operatorReceipt!==expected.operatorReceipt)
        fail("WRONG_PHYSICAL_OR_OPERATOR_RECEIPT",pk);
      if(!finiteArray(p.prefixIds,natural)||!equalArray(p.prefixIds,expected.prefixIds))fail("WRONG_EFFECTIVE_PREFIX_TOKEN_IDS",pk);
      if(p.prefillCount!==1)fail("NOT_EXACTLY_ONE_PARENT_PREFILL",pk);
      if(!validateSeal(p.sealBefore,expected.prefixIds.length)||!sameSeal(p.sealBefore,p.sealAfter))
        fail("PARENT_SEAL_OR_CURSOR_CHANGED",pk);
      else if(p.arm==="FULL"){
        const dk=key(p.rootId,p.sealBefore.kvDigest),first=fullDigestBindings.get(dk);
        if(first&&!equalArray(first,expected.prefixIds))fail("ALIASED_FULL_CACHE_CONTENT_FOR_DISTINCT_PREFIXES",pk);
        else fullDigestBindings.set(dk,expected.prefixIds);
      }
    }
    for(const c of packet.children){
      // Reject rather than ignore extra fields: candidate outputs cannot submit truthClass,
      // truthLetter, or any override of the independent frozen plan.
      if(!exactKeys(c,childFields)){fail("INVALID_CHILD_RECORD_OR_TRUTH_OVERRIDE","child");continue;}
      if(!str(c.rootId)||!str(c.pageId)||!ARMS.includes(c.arm)||!str(c.queryId)){
        fail("INVALID_CHILD_IDENTITY","child");continue;
      }
      const qk=key(c.rootId,c.pageId,c.arm,c.queryId),expected=plan.queryPlan.get(qk);
      if(!expected||seenChildren.has(qk)){fail("UNPLANNED_OR_DUPLICATE_CHILD",qk);continue;}
      seenChildren.set(qk,c);
      session(c,qk);event(c,qk);
      const p=seenParents.get(expected.pk),l=plan.parentPlan.get(expected.pk).prefixIds.length;
      if(!p||c.parentId!==p.parentId||c.parentEventId!==p.eventId||
         !(natural(c.eventIndex)&&natural(p.eventIndex)&&c.eventIndex>p.eventIndex))fail("WRONG_PARENT_OR_EVENT_ORDER",qk);
      if(!str(c.childId)||parentIds.has(c.childId)||childIds.has(c.childId))fail("CHILD_HANDLE_ALIAS",qk);
      else childIds.add(c.childId);
      if(!p||!sameSeal(c.parentSealBefore,p.sealBefore)||!sameSeal(c.parentSealAfter,p.sealAfter)||
         !sameSeal(c.parentSealBefore,c.parentSealAfter))fail("CHILD_REPORTED_PARENT_SEAL_CHANGED",qk);
      if(c.forkMethod!=="CLONE"||c.prefixReplayTokens!==0||c.startCursor!==l||
         c.decodeStartCursor!==l+expected.suffixIds.length)fail("WRONG_FORK_OR_CURSOR_OR_PREFIX_REPLAY",qk);
      if(!finiteArray(c.suffixIds,natural)||!equalArray(c.suffixIds,expected.suffixIds))fail("WRONG_EFFECTIVE_SUFFIX_TOKEN_IDS",qk);
    }
    for(const pk of plan.parentPlan.keys())if(!seenParents.has(pk))fail("MISSING_PLANNED_PARENT",pk);
    for(const qk of plan.queryPlan.keys())if(!seenChildren.has(qk))fail("MISSING_PLANNED_CHILD",qk);
    // Greedy/no-thinking control twins with identical effective input must produce
    // the same raw completion. A violation cannot establish which causal failure occurred.
    const controlInput=new Map();
    let identicalControlComparisons=0, conflictingTruthControlComparisons=0;
    for(const [qk,q] of plan.queryPlan){
      const p=plan.parentPlan.get(q.pk),c=seenChildren.get(qk);
      if(p.arm==="FULL"||!exactKeys(c?.frame,frameFields)||!finiteArray(c.frame.tokenIds,natural,0))continue;
      const ck=key(p.rootId,p.arm,p.prefixIds,q.suffixIds),first=controlInput.get(ck);
      if(!first){controlInput.set(ck,{frame:c.frame,truth:q.truthClass});continue;}
      identicalControlComparisons++;
      if(first.truth!==q.truthClass)conflictingTruthControlComparisons++;
      if(first.frame.stopReason!==c.frame.stopReason||!equalArray(first.frame.tokenIds,c.frame.tokenIds))
        fail("IDENTICAL_CONTROL_INPUT_DIVERGENT_FRAME",qk);
    }
    const frames=[];
    for(const [qk,q] of plan.queryPlan.entries()){
      const p=plan.parentPlan.get(q.pk),c=seenChildren.get(qk);
      const parsed=!c?{legal:false,status:"MISSING_FRAME",letter:null,rawTokenCount:0}:
        parseCore(c.frame,lex,Object.keys(q.options),plan.maxNewTokens);
      // Keep genuine inputs available to the private evaluator, not in CLI summaries.
      const rawEvidence={rawFinal:parsed.rawFinal??null,rawTokenIds:
        exactKeys(c?.frame,frameFields)&&finiteArray(c.frame.tokenIds,natural,0)?c.frame.tokenIds.slice():null,
        observedStopReason:exactKeys(c?.frame,frameFields)?c.frame.stopReason:null};
      if(errors.length!==0&&parsed.legal){
        frames.push({rootId:p.rootId,pageId:p.pageId,arm:p.arm,queryId:q.queryId,
          truthClass:q.truthClass,frameStatus:parsed.status,receiptUsable:false,legal:false,correct:false,
          letter:parsed.letter,rawTokenCount:parsed.rawTokenCount,...rawEvidence});
        continue;
      }
      frames.push({rootId:p.rootId,pageId:p.pageId,arm:p.arm,queryId:q.queryId,
        truthClass:q.truthClass,frameStatus:parsed.status,receiptUsable:errors.length===0,legal:parsed.legal,
        correct:parsed.legal&&q.options[parsed.letter]===q.truthClass,letter:parsed.letter,rawTokenCount:parsed.rawTokenCount,...rawEvidence});
    }
    return {...runtimeEvidence,receiptStatus:errors.length?"INVALID_RECEIPTS":"RECEIPTS_CONSISTENT",
      receiptIntegrity:errors.length===0,errors,frames,identicalControlComparisons,conflictingTruthControlComparisons,
      plannedParents:plan.parentPlan.size,plannedQueries:plan.queryPlan.size,
      legalFrames:frames.filter(r=>r.legal).length,correctFrames:frames.filter(r=>r.correct).length};
  }
  return Object.freeze({auditReceipts});
}

function makeNativeReceiptDevFixture(){
  const table=new Map([
    [1,"A"],[2,"B"],[3," \t"],[4,"\n"],[5,"A\u2028"],[6,"<thi"],[7,"nk>"],[8,"</think>"],
    [9,"only A"],[10,"E"],[11,"Ａ"],[151644,"<|im_start|>"],[151645,"<|im_end|>"],[151643,"<|endoftext|>"],
    ...Array.from({length:45},(_,i)=>[100+i,"prompt-"+(100+i)])
  ]);
  const revision=MODEL_REVISION,adapter={modelId:MODEL_ID,revision,eosIds:[151643],
    specialIds:[151643,151644,151645],isKnownId:x=>table.has(x),decode:(ids,opts)=>{
      if(opts.skipSpecialTokens!==false||opts.cleanUpTokenizationSpaces!==false)throw Error("decode flags");
      return ids.map(x=>table.get(x)).join("");
    }};
  const runId="synthetic-receipt-check";
  const pp=[],parents=[],children=[];
  const r="dev-root",hashOf=n=>n.toString(16).padStart(64,"0");
  for(let i=0;i<2;i++)for(let j=0;j<ARMS.length;j++){
    const pageId=i===0?"base":"flip0",arm=ARMS[j];
    const prefixIds=[100+j,105+(j===0?i:0),109],pageReceipt=hashOf(1+i),operatorReceipt=hashOf(16+j+(j===0?i*16:0));
    const queries=Array.from({length:2},(_,e)=>{
      const cls=e===0?(i===0?"POS":"NEG"):"NEG";
      return {queryId:"e"+e,suffixIds:[130+e,137],options:{A:"POS",B:"NEG"},truthClass:cls};
    });
    pp.push({rootId:r,pageId,arm,pageReceipt,operatorReceipt,prefixIds:prefixIds.slice(),queries});
    const parentId="parent-"+i+"-"+j, eventId="prefill-"+i+"-"+j;
    const seal={kvDigest:hashOf(32+j+(j===0?16*i:0)),seqLen:3,cursor:3,attentionLen:3,layout:"ATTENTION_ONLY"};
    parents.push({eventId,eventIndex:i*3+j,runId,modelRevision:revision,rootId:r,pageId,arm,parentId,
      pageReceipt,operatorReceipt,prefixIds:prefixIds.slice(),prefillCount:1,sealBefore:{...seal},sealAfter:{...seal}});
    for(const q of queries){
      // Fake FULL returns the locked class. Fake POWER/NULL are deliberately
      // constant for repeated controls; no model evidence comes from this fixture.
      const semantic=j===0?q.truthClass:q.queryId==="e0"?"POS":"NEG";
      children.push({eventId:"fork-"+i+"-"+j+"-"+q.queryId,eventIndex:100+children.length,runId,
        modelRevision:revision,rootId:r,pageId,arm,queryId:q.queryId,parentId,parentEventId:eventId,
        childId:"child-"+i+"-"+j+"-"+q.queryId,suffixIds:q.suffixIds.slice(),forkMethod:"CLONE",
        parentSealBefore:{...seal},parentSealAfter:{...seal},startCursor:3,decodeStartCursor:5,
        prefixReplayTokens:0,frame:{tokenIds:[semantic==="POS"?1:2,151643],stopReason:"EOS"}});
    }
  }
  return {plan:{runId,modelId:MODEL_ID,modelRevision:revision,frameMode:"QWEN25_NO_THINKING",
    maxNewTokens:5,parents:pp},adapter,packet:{parents,children}};
}
function runNativeReceiptDevFixtures(){
  let assertions=0; const cases=[];
  const check=(ok,name)=>{assertions++;if(!ok)throw new Error(name);};
  const {adapter}=makeNativeReceiptDevFixture();
  function frame(name,tokenIds,stopReason,expected,letters=["A","B"]){
    const item={tokenIds,stopReason}, result=parseNativeFrame(item,adapter,letters);
    check(result.status===expected,name+" got "+result.status);
    check(result.legal===(expected==="LEGAL_FRAME"),name+" legality");
    cases.push({name,status:result.status});
  }
  frame("natural EOS and exact ASCII letter",[1,151643],"EOS","LEGAL_FRAME");
  frame("EOS on exactly budgeted fifth token",[3,1,4,3,151643],"EOS","LEGAL_FRAME");
  frame("registered ChatML end is not the official base EOS",[2,151645],"EOS","MISSING_TERMINAL_EOS");
  frame("ChatML end before base EOS is a forbidden special",[2,151645,151643],"EOS","UNEXPECTED_SPECIAL_TOKEN");
  frame("explicit 5-way alphabet",[10,151643],"EOS","LEGAL_FRAME",["A","B","C","D","E"]);
  frame("letter out of this query's alphabet",[10,151643],"EOS","INVALID_FINAL_LETTER");
  frame("enclosing Unicode line separator rejected",[5,151643],"EOS","INVALID_FINAL_LETTER");
  frame("full-width homoglyph not accepted",[11,151643],"EOS","INVALID_FINAL_LETTER");
  frame("ASCII letter alone is not EOS",[1],"CAP","CAP_REACHED_NO_NATURAL_EOS");
  frame("reported EOS missing in raw trace",[1,3,4],"EOS","MISSING_TERMINAL_EOS");
  frame("rollout after earlier EOS is invalid",[1,151643,3,151643],"EOS","EOS_BEFORE_FRAME_END");
  frame("unexpected special not stripped from answer",[1,151644,151644,151644,151643],"EOS","UNEXPECTED_SPECIAL_TOKEN");
  frame("split thought markup rejected in no-thinking mode",[6,7,1,8,151643],"EOS","THINK_MARKUP_FORBIDDEN");
  frame("natural EOS does not make over-budget output legal",[3,3,3,1,4,151643],"EOS","OUTPUT_TOKEN_BUDGET_EXCEEDED");
  frame("unknown token rejected before decode",[999,151643],"EOS","UNKNOWN_TOKEN_ID");
  frame("no numeric-string coercion",["1",151643],"EOS","INVALID_RAW_TOKEN_IDS");
  frame("explanatory text is not an answer",[9,151643],"EOS","INVALID_FINAL_LETTER");
  frame("output truncated after think marker at cap",[6,7,1],"CAP","CAP_REACHED_NO_NATURAL_EOS");
  frame("lying about stop cannot yield credit",[1,151643],"OTHER","INVALID_OR_MISSING_STOP_REASON");
  function audit(name,change,predicate,changeBeforePlan=false){
    const {plan,adapter,packet}=makeNativeReceiptDevFixture();
    if(changeBeforePlan)change(plan,packet);
    const a=createNativeRuntimeAuditor(plan,adapter);
    if(!changeBeforePlan)change(plan,packet);
    const result=a.auditReceipts(packet);
    check(predicate(result),name+" got "+JSON.stringify(result.errors));
    check(result.nativeGatePass===false&&result.runtimeStatus===RUNTIME_STATUS&&result.actualModelCalls===0,name+" never model evidence");
    cases.push({name,status:result.receiptStatus});
  }
  const has=(out,code)=>out.errors.some(e=>e.code===code);
  audit("synthetic well-formed, two late children per isolated parent and contradiction controls",()=>{},
    r=>r.receiptIntegrity&&r.plannedParents===6&&r.plannedQueries===12&&r.legalFrames===12&&r.correctFrames===10&&r.frames[0].rawFinal==="A"&&r.frames[0].rawTokenIds[1]===MODEL_EOS_ID&&r.frames[0].observedStopReason==="EOS"&&
      r.identicalControlComparisons===4&&r.conflictingTruthControlComparisons===2);
  audit("numeric B2 composition classes remain numbers including zero",(p)=>{
    for(const parent of p.parents){
      const q=parent.queries[1];q.options={A:0,B:3,C:2,D:1};q.truthClass=3;
    }
  },r=>r.receiptIntegrity&&r.correctFrames===10&&r.frames.filter(x=>x.queryId==="e1").every(x=>x.truthClass===3),true);
  audit("numeric zero composition class is accepted without truthiness checks",(p,ev)=>{
    for(const parent of p.parents){
      const q=parent.queries[1];q.options={A:0,B:3,C:2,D:1};q.truthClass=0;
    }
    ev.children.filter(q=>q.queryId==="e1").forEach(q=>q.frame.tokenIds[0]=1);
  },r=>r.receiptIntegrity&&r.correctFrames===10&&r.frames.filter(x=>x.queryId==="e1").every(x=>x.truthClass===0),true);
  audit("wrong immutable parent across controls despite matching output",(_p,ev)=>{
    const other=ev.parents[1];ev.children[0].parentId=other.parentId;ev.children[0].parentEventId=other.eventId;
  },r=>has(r,"WRONG_PARENT_OR_EVENT_ORDER")&&r.correctFrames===0);
  audit("alias parent handle across FULL and POWER",(_p,ev)=>ev.parents[1].parentId=ev.parents[0].parentId,
    r=>has(r,"PARENT_HANDLE_ALIAS"));
  audit("reuse child handle across two late questions",(_p,ev)=>ev.children[1].childId=ev.children[0].childId,
    r=>has(r,"CHILD_HANDLE_ALIAS"));
  audit("recycle parent event identity for child",(_p,ev)=>ev.children[0].eventId=ev.parents[0].eventId,
    r=>has(r,"DUPLICATE_OR_INVALID_EVENT_IDENTITY"));
  audit("no child before its prefill event",(_p,ev)=>ev.children[0].eventIndex=0,
    r=>has(r,"WRONG_PARENT_OR_EVENT_ORDER"));
  audit("child input prefix replay",(_p,ev)=>ev.children[0].prefixReplayTokens=1,
    r=>has(r,"WRONG_FORK_OR_CURSOR_OR_PREFIX_REPLAY"));
  audit("child stale suffix cursor",(_p,ev)=>ev.children[0].decodeStartCursor=4,
    r=>has(r,"WRONG_FORK_OR_CURSOR_OR_PREFIX_REPLAY"));
  audit("unbound parent effective prefix cannot be scored",(_p,ev)=>ev.parents[0].prefixIds[2]=110,
    r=>has(r,"WRONG_EFFECTIVE_PREFIX_TOKEN_IDS"));
  audit("child actual suffix differs from frozen question",(_p,ev)=>ev.children[0].suffixIds[0]=134,
    r=>has(r,"WRONG_EFFECTIVE_SUFFIX_TOKEN_IDS"));
  audit("child actual suffix rejects sparse array",(_p,ev)=>delete ev.children[0].suffixIds[0],
    r=>has(r,"WRONG_EFFECTIVE_SUFFIX_TOKEN_IDS"));
  audit("parent cursor mutation even with same tensor digest",(_p,ev)=>ev.parents[0].sealAfter.cursor=9,
    r=>has(r,"PARENT_SEAL_OR_CURSOR_CHANGED"));
  audit("reported post-fork KV mutation",(_p,ev)=>ev.children[0].parentSealAfter.kvDigest="b".repeat(64),
    r=>has(r,"CHILD_REPORTED_PARENT_SEAL_CHANGED"));
  audit("physical page binding cannot be replaced",(_p,ev)=>ev.parents[0].pageReceipt=ev.parents[3].pageReceipt,
    r=>has(r,"WRONG_PHYSICAL_OR_OPERATOR_RECEIPT"));
  audit("second parent prefill disqualifies receipt",(_p,ev)=>ev.parents[0].prefillCount=2,
    r=>has(r,"NOT_EXACTLY_ONE_PARENT_PREFILL"));
  audit("different actual FULL prefixes cannot report identical content within one root",(_p,ev)=>{
    const digest=ev.parents[0].sealBefore.kvDigest, later=ev.parents[3];
    later.sealBefore.kvDigest=later.sealAfter.kvDigest=digest;
    ev.children.filter(q=>q.parentId===later.parentId).forEach(q=>{
      q.parentSealBefore.kvDigest=q.parentSealAfter.kvDigest=digest;
    });
  },r=>has(r,"ALIASED_FULL_CACHE_CONTENT_FOR_DISTINCT_PREFIXES"));
  audit("candidate output may not overwrite truth",(_p,ev)=>ev.children[0].truthClass="NEG",
    r=>has(r,"INVALID_CHILD_RECORD_OR_TRUTH_OVERRIDE")&&r.frames[0].truthClass==="POS"&&r.correctFrames===0);
  audit("candidate raw frame may not carry a replacement truth",(_p,ev)=>ev.children[0].frame.truthClass="NEG",
    r=>r.receiptIntegrity&&r.frames[0].truthClass==="POS"&&r.frames[0].frameStatus==="INVALID_RAW_FRAME_RECORD"&&r.correctFrames===9);
  audit("external mutation of plan after freeze is ignored",(p)=>{p.parents[0].queries[0].truthClass="NEG";p.parents[0].prefixIds[0]=141;},
    r=>r.receiptIntegrity&&r.correctFrames===10&&r.frames[0].truthClass==="POS");
  audit("hidden contradictory control output not a success",(_p,ev)=>{ev.children[8].frame.tokenIds[0]=2;},
    r=>has(r,"IDENTICAL_CONTROL_INPUT_DIVERGENT_FRAME")&&r.correctFrames===0);
  audit("wrong model revision disqualifies candidate output",(_p,ev)=>ev.children[0].modelRevision="unknown",
    r=>has(r,"WRONG_RUN_OR_MODEL_REVISION"));
  const noFrame=makeNativeReceiptDevFixture(), status=createNativeRuntimeAuditor(noFrame.plan,noFrame.adapter).auditReceipts(null);
  check(status.receiptStatus==="NO_RECEIPTS"&&status.runtimeStatus===RUNTIME_STATUS&&
    status.nativeGatePass===false&&status.legalFrames===0,"missing real frames");
  cases.push({name:"missing real frames",status:status.receiptStatus});
  function rejected(name,mutate){
    const {plan,adapter}=makeNativeReceiptDevFixture();mutate(plan,adapter);
    let thrown=false;try{createNativeRuntimeAuditor(plan,adapter);}catch(e){if(!(e instanceof TypeError))throw e;thrown=true;}
    check(thrown,name);cases.push({name,status:"REJECTED_PLAN"});
  }
  rejected("thinking mode not silently enabled",p=>p.frameMode="THINKING");
  rejected("planned FULL alone cannot omit whole controls",p=>p.parents=p.parents.filter(x=>x.arm==="FULL"));
  rejected("a registered control cannot silently omit a query",p=>p.parents[1].queries.pop());
  rejected("control prompt may not swap its independent truth",p=>p.parents[1].queries[0].truthClass="NEG");
  rejected("numeric B2 classes cannot be mixed with strings",p=>{
    p.parents[0].queries[0].options={A:0,B:1,C:"2",D:3};p.parents[0].queries[0].truthClass=0;
  });
  rejected("numeric truth cannot be replaced by its string form",p=>{
    p.parents[0].queries[0].options={A:0,B:1,C:2,D:3};p.parents[0].queries[0].truthClass="0";
  });
  rejected("live protocol cannot use a Qwen3.5 tokenizer",(_p,t)=>t.modelId="Qwen/Qwen3.5-4B");
  rejected("live protocol requires the exact base model revision",(_p,t)=>t.revision="unlocked");
  rejected("ChatML end cannot be registered as an alternative EOS",(_p,t)=>t.eosIds=[151643,151645]);
  rejected("ChatML boundary cannot be hidden from the special registry",(_p,t)=>t.specialIds=[151643,151644]);
  return {runtimeStatus:RUNTIME_STATUS,nativeGatePass:false,testCount:cases.length,assertions,cases};
}

export {MODEL_ID,MODEL_REVISION,MODEL_EOS_ID,RUNTIME_STATUS,parseNativeFrame,createNativeRuntimeAuditor,makeNativeReceiptDevFixture,runNativeReceiptDevFixtures};

