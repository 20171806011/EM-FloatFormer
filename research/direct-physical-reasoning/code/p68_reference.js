// Reproduction: node p68_reference.js
function run() {
"use strict";
// Synthetic arithmetic only. Save as p68_reference.js; Node.js 18+; no dependencies.
const assert=(x,msg)=>{if(!x)throw Error(msg)};
const near=(x,y,tol=1e-10)=>Math.abs(x-y)<=tol*Math.max(1,Math.abs(x),Math.abs(y));
const norm=x=>Math.max(...x.map(Math.abs)), make=(x,y)=>[x,y];
const zero=[0,0], id=[[1,0],[0,1]], tag="vec2[dimensionless,linf]";
// Energy and latency below are dimensionless model tokens, not joules or seconds.
// Each P operation is the stated lower-level map + coordinatewise unsaturated
// nearest rounding; exact domain [-4,4]^2. All bridge conversions preserve values.
const mk=(family,A,b,q,de,pe,dt,pt,rectify=false)=>({family,A,b,q,de,pe,dt,pt,rectify,inType:tag,outType:tag,range:4});
const ir=[
 mk("bias",id,make(1/8,-1/8),1/32,6,1,5,2),
 mk("diffuse",[[3/4,1/4],[1/4,3/4]],zero,1/32,8,2,6,2),
 mk("damp",[[1/2,0],[0,1/2]],zero,1/64,6,1,5,2),
 mk("rectify",id,zero,1/32,5,2,3,2,true),
 mk("active-affine",[[1,-1/2],[1/2,1]],zero,1/8,9,5,6,4),
 mk("mix+bias",[[1/2,1/2],[-1/4,3/4]],make(1/16,-1/8),1/32,7,2,5,2)
];
// Lower into an explicit two-coordinate primitive program, not a physical experiment.
// Every target family must specify capabilities; active gains/rectification are not passive mixing.
const lower=v=>{
  const rows=v.A;
  const common=[];
  const ident=rows[0][0]===1&&rows[0][1]===0&&rows[1][0]===0&&rows[1][1]===1;
  const diagonal=rows[0][1]===0&&rows[1][0]===0;
  const noBias=v.b[0]===0&&v.b[1]===0;
  if(v.family==="bias"){assert(ident&&!v.rectify,"invalid bias");}
  else if(v.family==="diffuse"){
    assert(noBias&&!v.rectify&&rows.every(row=>row.every(x=>x>=0)&&row[0]+row[1]===1)
       &&rows[0][1]===rows[1][0],"invalid symmetric diffusion");
    common.push(["mix",rows[0][1]]);
  }else if(v.family==="damp"){
    assert(noBias&&!v.rectify&&diagonal&&rows[0][0]===rows[1][1]&&rows[0][0]>=0&&rows[0][0]<=1,"invalid damping");
    common.push(["scale",rows[0][0]]);
  }else if(v.family==="rectify"){assert(ident&&noBias&&v.rectify,"invalid rectify");}
  else if(["active-affine","mix+bias"].includes(v.family)){assert(!v.rectify,"invalid generic affine");common.push(["matrix",rows]);}
  else throw Error("no primitive mapping");
  if(!noBias)common.push(["add",v.b]);
  if(v.rectify)common.push(["relu"]);
  common.push(["round",v.q]);
  return common;
};
const physicalIR=ir.map(lower);
const unit=1/1024, n=ir.length;
function typecheck(nodes) {
 let bound=1, prior=tag;
 for(const v of nodes) {
  assert(prior===v.inType&&v.outType===tag&&v.A.length===2&&v.A.every(row=>row.length===2&&row.every(Number.isFinite))&&v.b.length===2&&v.b.every(Number.isFinite),"shape/units");
  assert(v.q>0&&v.range>0&&[v.de,v.dt,v.pe,v.pt].every(t=>Number.isInteger(t)&&t>=0),"tariff");
  const L=Math.max(...v.A.map(row=>row.reduce((s,x)=>s+Math.abs(x),0)));
  // Check the common reachable tube for all starts in [-1,1]^2 and all placements, including quantization.
  bound=L*bound+norm(v.b)+v.q/2;
  assert(bound<=v.range,"unsafe domain before/after quantization");
  prior=v.outType;
 }
 return bound;
}
const tube=typecheck(ir);
const L=ir.map(v=>Math.max(...v.A.map(row=>row.reduce((s,x)=>s+Math.abs(x),0))));
const weight=ir.map((_,i)=>L.slice(i+1).reduce((a,z)=>a*z,1));
const errTick=ir.map((v,i)=>weight[i]*v.q/(2*unit));
assert(errTick.every(Number.isInteger),"use a finer dyadic tick");
const bridge={E:4,T:2}, init=()=>({plan:"",last:"D",energy:0,time:0,ticks:0});
const advance=(s,i,m,br=bridge)=>{
 const v=ir[i],p=m==="P",c=Number(m!==s.last);
 return {plan:s.plan+m,last:m,energy:s.energy+(p?v.pe:v.de)+br.E*c,
 time:s.time+(p?v.pt:v.dt)+br.T*c,ticks:s.ticks+(p?errTick[i]:0)};
};
const finish=(s,br=bridge)=>({...s,energy:s.energy+(s.last==="P"?br.E:0),time:s.time+(s.last==="P"?br.T:0)});
const canon=s=>[s.energy,s.time,s.ticks,s.plan];
const cmp=(s,t)=>{let a=canon(s),b=canon(t);for(let j=0;j<4;j++){if(a[j]<b[j])return -1;if(a[j]>b[j])return 1;}return 0;};
function compileAll(br=bridge) {
 let states=[init()];
 for(let i=0;i<n;i++){
  let next=new Map;
  for(const s of states)for(const m of ["D","P"]){
    const z=advance(s,i,m,br),k=[z.last,z.ticks,z.time].join(":");
    const old=next.get(k); if(!old||cmp(z,old)<0)next.set(k,z);
  }
  states=[...next.values()];
 }
 return states.map(s=>finish(s,br)).sort(cmp);
}
const choose=(s,B,T)=>s.find(z=>z.ticks<=B&&z.time<=T);
const key=z=>[z.energy,z.time,z.ticks].join("/");
const pareto=list=>list.filter((s,i)=>!list.some((p,j)=>j!==i&&p.energy<=s.energy&&p.time<=s.time&&p.ticks<=s.ticks&&(p.energy<s.energy||p.time<s.time||p.ticks<s.ticks))).map(s=>[s.plan,s.energy,s.time,s.ticks]);
const dp=compileAll();
const all=Array.from({length:2**n},(_,k)=>finish(Array.from({length:n},(_,i)=>(k>>i&1)?"P":"D").reduce((s,m,i)=>advance(s,i,m),init()))).sort(cmp);
let budgetChecks=0;
for(let b=0;b<=Math.max(...all.map(s=>s.ticks));b++)for(let t=0;t<=Math.max(...all.map(s=>s.time));t++){
 const a=choose(dp,b,t),c=choose(all,b,t);assert((a&&a.plan)===(c&&c.plan),"DP/brute mismatch");budgetChecks++;
}
const frontier=pareto(dp), digital=all.find(z=>z.plan==="D".repeat(n)), physical=all.find(z=>z.plan==="P".repeat(n));
function op(v,x,phys){
 let y=v.A.map((row,j)=>row[0]*x[0]+row[1]*x[1]+v.b[j]);
 if(v.rectify)y=y.map(t=>Math.max(0,t));
 if(phys)y=y.map(t=>Math.round(t/v.q)*v.q);
 return y;
}
function targetProgram(program,x){
 for(const [tag,v] of program) {
  if(tag==="mix") {const [a,b]=x;x=[(1-v)*a+v*b,v*a+(1-v)*b];}
  else if(tag==="scale")x=x.map(t=>t*v);
  else if(tag==="matrix")x=v.map(row=>row[0]*x[0]+row[1]*x[1]);
  else if(tag==="add")x=x.map((t,j)=>t+v[j]);
  else if(tag==="relu")x=x.map(t=>Math.max(0,t));
  else if(tag==="round")x=x.map(t=>Math.round(t/v)*v);
  else throw Error("unknown primitive");
 }
 return x;
}
function evaluate(plan,x){for(let i=0;i<n;i++)x=plan[i]==="P"?targetProgram(physicalIR[i],x):op(ir[i],x,false);return x;}
// Legal digital fusion in this ideal dyadic graph. One dense affine costs 9 energy/6 time
// tokens in the optional fixed dense-op tariff; ReLU is priced as in the original graph.
const fuseSeq=vs=>{
 let A=id,b=[0,0];
 for(const z of vs){
   assert(!z.rectify,"do not move fusion across ReLU");
   b=z.A.map((row,j)=>row[0]*b[0]+row[1]*b[1]+z.b[j]);
   A=z.A.map(row=>[0,1].map(c=>row[0]*A[0][c]+row[1]*A[1][c]));
 }
 return {A,b,rectify:false};
};
const fused=[fuseSeq(ir.slice(0,3)),ir[3],fuseSeq(ir.slice(4))];let fusionChecks=0;
const cap={ticks:72,time:33};const sel=choose(dp,cap.ticks,cap.time);
assert(sel&&sel.plan.includes("P")&&sel.plan.includes("D"),"selection must be hybrid");
const nocross=choose(compileAll({E:0,T:0}),cap.ticks,cap.time);
const billWithCross=all.find(s=>s.plan===nocross.plan);let wrongPublished=0,published=0,fallback=0,disagree=0,maxObserved=0,checks=0,tightest=0;
const byPlan=new Map(all.map(s=>[s.plan,0]));
let actualLoweringChecks=0;
for(let i=-32;i<=32;i++)for(let j=-32;j<=32;j++){
 const x=make(i/32,j/32), ref=evaluate(digital.plan,x);
 const yf=fused.reduce((v,z)=>op(z,v,false),x);
 assert(yf[0]===ref[0]&&yf[1]===ref[1],"digital fusion");fusionChecks++;
 for(let k=0;k<n;k++){const y=op(ir[k],x,true),z=targetProgram(physicalIR[k],x);assert(y[0]===z[0]&&y[1]===z[1],"lowering mismatch");actualLoweringChecks++;}
 for(const s of all){
   const y=evaluate(s.plan,x),actual=norm(y.map((v,k)=>v-ref[k])),bound=s.ticks*unit;
   assert(actual<=bound,"certificate violated"); checks++; byPlan.set(s.plan,Math.max(byPlan.get(s.plan),actual));
   if(bound>0)tightest=Math.max(tightest,actual/bound);
   if(s.plan===sel.plan){
     maxObserved=Math.max(maxObserved,actual);const t=1/8,r=bound,label=ref[0]>=t;
     if((y[0]>=t)!==label)disagree++;
     if(y[0]-r>t||y[0]+r<t){published++;if((y[0]>=t)!==label)wrongPublished++;}
     else fallback++;
   }
 }
}
const total=65**2;assert(published+fallback===total&&!wrongPublished,"interval gate");
function reject(v){try{typecheck(v);return false;}catch(e){return true;}}
assert(reject([{...ir[0],inType:"meter"}])&&reject([{...ir[0],range:1/2}]),"type/range negatives");
let lowerRejected=false;
try{lower({...ir[4],family:"damp"});}catch(e){lowerRejected=true;}assert(lowerRejected,"gain mislabeled as damping");
const a=[.5,1,2,.75],b=[2,.25,1,3],eps=.125;
const sum=x=>x.reduce((w,v)=>w+v,0), idx=a.map((_,i)=>i);
const S0=sum(idx.map(i=>a[i]*Math.sqrt(b[i]))), S1=sum(idx.map(i=>a[i]**(2/3)*b[i]**(1/3)));
const std0=idx.map(i=>eps*Math.sqrt(Math.sqrt(b[i])/(a[i]*S0)));
const std1=idx.map(i=>eps*(b[i]/a[i])**(1/3)/S1);
const V=(std,rho)=>(1-rho)*sum(idx.map(i=>(a[i]*std[i])**2))+rho*sum(idx.map(i=>a[i]*std[i]))**2;
const E=std=>sum(idx.map(i=>b[i]/std[i]**2));
assert(near(V(std0,0),eps**2)&&near(V(std1,1),eps**2)&&near(E(std0),S0**2/eps**2)&&near(E(std1),S1**3/eps**2),"allocation law");
const rho=.375,g=[.5,-1,2,-.75],si=[.25,.5,.125,.375];
// Enumerate 2^5 equally likely common/individual signs; attain the correlated variance envelope.
let varEnumerated=0;
for(let k=0;k<32;k++){const z=Array.from({length:5},(_,j)=>(k>>j&1)?1:-1);
 const sample=sum(idx.map(i=>g[i]*si[i]*Math.sign(g[i])*(Math.sqrt(rho)*z[0]+Math.sqrt(1-rho)*z[i+1])));varEnumerated+=sample**2/32;}
assert(near(varEnumerated,V(si,rho)),"correlation envelope");
const transient=4*10*.9**9;assert(transient>15,"Jordan");
const thermalRatioForExtraBit=4**11/4**10,awgnBitsPerS=1000*Math.log2(1+3),packingMin=Math.ceil(1/(1/64));
const pick=z=>({plan:z.plan,E:z.energy,T:z.time,r:z.ticks*unit});
return {scope:"synthetic 2D dyadic arithmetic; E and T are dimensionless tariffs",costs:{bridge,nodes:ir.map(v=>[v.family,v.de,v.pe,v.dt,v.pt])},
 input:"all 4225 lattice points (i/32,j/32), -32<=i,j<=32; proofs cover full input square",operations:n,tube_bound:tube,L,downstream:weight,errorTicks:errTick,budgetChecks,
 loweringChecks:actualLoweringChecks,primitive_programs:physicalIR.map(arr=>arr.map(x=>x[0])),certificateChecks:checks,largest_empirical_to_certificate_ratio:tightest,frontier_plan_energy_time_ticks:frontier,
 baseline:pick(digital),optional_dense_digital_fused:{E:2*9+ir[3].de,T:2*6+ir[3].dt,r:0,fusionChecks,tariff:"two dense affine calls at (9,6) each plus the original rectifier; larger rewrite library, not in 64 placement search"},allAlternative:pick(physical),selected:{budget:cap,...pick(sel),max_observed:maxObserved},
 remove_cross_tariffs:{estimated:pick(nocross),correct_rebill:pick(billWithCross)},threshold:{value:1/8,published,fallback,raw_sign_disagreements:disagree,wrong_published:wrongPublished,
 total,expected_E_with_clean_recompute:sel.energy+fallback/total*digital.energy,worst_T_with_clean_recompute:sel.time+digital.time,
 note:"assumes original input retained free; priced checkpoints, checks and overhead would be additional"},
 resources:{holding_energy_independent:E(std0),holding_energy_unknown_corr:E(std1),rms:eps,attained_var_at_rho_0_375:varEnumerated,
 Jordan_n_10_first_component:transient,thermal_ratio_per_bit:thermalRatioForExtraBit,awgn_bits_s_example:awgnBitsPerS,cover_example:packingMin}};
}
console.log(JSON.stringify(run(), null, 2));
