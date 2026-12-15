// Node >=18, CPU only. Independent branch noise, six old readings and five fresh per query.
const bits = "000011110011011001110001010001001010010110011100110101111110111001011010011000110010100000010001111100001100100110000010101110110101111110000111000110001100110011001001001011011011001001100110000010101101001001000001100110011001000001111000111001000011001101010000001010111100110001110111111110011011001001010110110111010000010101110010011010010010001010101111111001001100001110001000";
const G=[[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]], n=384, s=Math.sqrt(20);
const h=(i,a)=>G[a][1]|G[a][i&3]<<2|G[a][(i>>2)&3]<<4|G[a][(i>>4)&3]<<6|G[a][(i>>6)&3]<<8;
const H=Array.from({length:192},(_,i)=>[1,2].map(a=>h(i,a)|(+bits[2*i+a-1]<<10))), axes=H.flat();
const T=new Uint32Array(2048);
for(let i=0;i<192;i++)for(let j=i+1;j<192;j++) {
  const [a,b]=H[i],[c,d]=H[j];
  for(const x of [a,b,a^b])for(const y of [c,d,c^d])T[x^y]++;
}
const weights=axes.map(a=>T[a]), m=Math.min(...weights);
if(T.reduce((a,b)=>a+b,0)!==165024 || new Set(axes).size!==384 || axes.includes(0) || T[0]!==0 || m!==39)throw Error("bad combinatorial replay");
function Q(x) {
  let v=0;
  const n=1536, h=(13-x)/n;
  for(let i=0;i<=n;i++)v+=(i===0||i===n?1:i%2?4:2)*Math.exp(-.5*(x+i*h)**2);
  return v*h/(3*Math.sqrt(2*Math.PI));
}
function dp(rw) {
  let p=new Float64Array(2048); p[0]=1;
  for(const [i,a] of axes.entries()) {
    const [r,w]=rw[i]; p=p.map((v,j)=>r*v+w*p[j^a]);
  }
  return p;
}
const q6=Q(Math.sqrt(24)), old=dp(axes.map(()=>[1-q6,q6]));
function assess(t) {
  let suc=0;
  const p=dp(t.map(z=>[1-Q(s*(1-z)),Q(s*(1+z))]));
  for(let i=0;i<2048;i++) {
    if(old[i]*p[i]<1e-20)continue;
    let ll=0;
    for(let j=0;j<2048;j++)if(T[j])ll+=T[j]*Math.log1p(-p[i^j]);
    suc+=old[i]*p[i]*Math.exp(ll);
  }
  return 1-suc;
}
const zero=assess(axes.map(()=>0)), uni=assess(axes.map(()=>.10)), weighted=assess(weights.map(w=>Math.log((1+Math.sqrt(1+4*w))/2)/20-.005));
const e=n*(n-1)*(n-2)/6*(Q(s)+1e-9)**3;
const high=1-Math.exp(-n*(Q(.82*s)-1e-9))-e;
let lower=high;
for(let k=0;k<900;k++) {
  const a=k*.0002,b=(k+1)*.0002;
  const u0=Math.max(0,n*(Q(s*(1-a))-1e-9)),u1=n*(Q(s*(1-b))+1e-9);
  const v=Math.max(0,Q(s*(1+b))-1e-9);
  lower=Math.min(lower,1-(Math.exp(-u0)+e)*Math.exp(-m*n*v*Math.max(0,1-u1)));
}
const overall=lower*(1-q6-1e-9)**n;
console.log(JSON.stringify({edits:165024,zeroSyndromeEdits:T[0],minimumSingleAxisCompetitors:m,hardFailure:zero,uniformMarginFailure:uni,weightedMarginFailure:weighted,conservativeMarginClassFailure:overall},null,2));
if(!(zero>.075&&uni>.019&&weighted>.019&&overall>.0168))throw Error("unexpected score");
