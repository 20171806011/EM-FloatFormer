import { runQueryAuditSelfTest } from "./query_audit.mjs";
import { runWrongParentDevFixtures, scoreWrongParent, makeWrongParentDevFixture } from "./wrong_parent_scorer.mjs";

export function enumerateCompositionFamily() {
  const matchings=[[[0,1],[2,3]],[[0,2],[1,3]],[[0,3],[1,2]]];
  const options=matchings.map(m=>[0,1,2,3].map(flags=>{
    const v=[0,0,0,0];
    m.forEach(([a,b],j)=>{const d=(flags&(1<<j))?-1:1;v[a]-=d;v[b]+=d;});
    return v;
  }));
  const unique=[...new Map(options.flat().map(v=>[v.join(','),v])).values()];
  const result={aliased:0,nonaliased:0,residualParityViolations:0,violations:[]};
  for(const a of unique)for(const b of unique){
    // Enumerate the six distinct coefficient vectors, not their matching multiplicities.
    const alias=a.every((v,i)=>v===b[i])||a.every((v,i)=>v===-b[i]);
    if(alias)result.aliased++;else result.nonaliased++;
    const counts={};let wrongParity=0;
    for(let i=0;i<256;i++){
      const x=[0,2,4,6].map(j=>(i>>j)&3);
      const mod=z=>((z%4)+4)%4;
      const ca=mod(a.reduce((t,y,k)=>t+y*x[k],0)),cb=mod(b.reduce((t,y,k)=>t+y*x[k],0));
      if((ca&1)!==(cb&1))wrongParity++;
      const key=ca+","+cb;counts[key]=(counts[key]??0)+1;
    }
    result.residualParityViolations+=wrongParity;
    if(Object.keys(counts).length!==(alias?4:8)||Object.values(counts).some(v=>v!==(alias?64:32)))
      result.violations.push({a,b,alias,counts});
  }
  return result;
}

export function exhaustiveWrongParent(Score, Fixture) {
  let strictPass=0, oldStyleFalsePositive=0, fullyLegalOldStyleFalsePositive=0;
  for(let n=0;n<729;n++){
    const f=Fixture();let v=n;
    for(let i=0;i<6;i++){
      f.rows[i].response.rawFinal=["A","B","A B"][v%3];v=Math.floor(v/3);
    }
    const r=Score(f);
    if(r.productionPass)strictPass++;
    else if(r.pairChecks.every(z=>z.mereAffectedFlip)){
      oldStyleFalsePositive++;
      if(r.score.legalRows===6)fullyLegalOldStyleFalsePositive++;
    }
  }
  if(strictPass!==1||oldStyleFalsePositive!==35||fullyLegalOldStyleFalsePositive!==15)
    throw new Error("Unexpected exhaustive wrong-parent matrix");
  return {checked:729,strictPass,oldStyleFalsePositive,fullyLegalOldStyleFalsePositive};
}

const query=runQueryAuditSelfTest();
const scorer=runWrongParentDevFixtures();
const exhaustive=exhaustiveWrongParent(scoreWrongParent,makeWrongParentDevFixture);
const composition=enumerateCompositionFamily();
if(composition.aliased!==12||composition.nonaliased!==24||composition.residualParityViolations||composition.violations.length)
  throw new Error("Composition-family arithmetic mismatch.");
console.log(JSON.stringify({query,scorer,exhaustive,composition},null,2));
