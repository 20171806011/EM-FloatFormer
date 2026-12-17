// Node.js, no dependencies. Independent finite verification: n=4.
// Each of 53 predetermined probe-menu fixtures tests the exact max code-cell size.
// Finite check only; the general mathematical argument is separate.
import assert from 'node:assert/strict';
const n = 4, N = 1 << n;
const pop = x => { let k = 0; for (; x; x &= x - 1) k++; return k; };
const lowBit = x => x & -x;
let seed = 0x72a34e31;
const rnd = () => seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
const fixture = [
  Array.from({length:n}, () => [1,2,4,8]),
  Array.from({length:n}, () => [3,5,9,6,10,12,7,11,13,14]),
  Array.from({length:n}, () => [1,2]),
  Array.from({length:n}, (_,i) => [1<<i]),
  Array.from({length:n}, (_,i) => i<2 ? [1,2] : [4,8]),
  ...Array.from({length:48}, (_,j) => Array.from({length:n}, () =>
    Array.from({length:j%3+1}, () => 1+((rnd()>>>16)%15))))
];
const pat = [1,2,4,8].map(m =>
  Array.from({length:N}, (_,x) => (x&m) ? 1<<x : 0).reduce((a,b) => a|b,0));
let checked=0;
for (const menus of fixture) {
  const good = [];
  for (let g=1;g<N;g++) {
    if (menus.every((mm,i) => !(g>>i&1) || mm.every(m => m&g))) good.push(g);
  }
  const dp = new Uint8Array(N);
  for (let A=1;A<N;A++) {
    const b=lowBit(A);
    dp[A]=dp[A^b];
    for (const g of good)
      if ((g&b) && (g&A)===g) dp[A]=Math.max(dp[A],1+dp[A^g]);
  }
  let max=0;
  for (let cell=1;cell<(1<<N);cell++) {
    const size=pop(cell);
    if (size<=max) continue;
    let valid=true;
    for (let i=0;i<n && valid;i++) {
      if (!(pat[i]&cell) || (pat[i]&cell)===cell) continue;
      // Check all opposite-target pairs directly. Do not quotient columns
      // up to complement here: that is the mathematical characterization.
      const want=menus[i].every(m=>{
        for(let j=0;j<n;j++) if(m>>j&1){
          let sep=true;
          for(let x=0;x<N && sep;x++) if(cell>>x&1){
            for(let y=x+1;y<N;y++) if(cell>>y&1 &&
              ((x^y)>>i&1) && !((x^y)>>j&1)) {sep=false;break;}
          }
          if(sep)return true;
        }
        return false;
      });
      valid=want;
    }
    checked++;
    if(valid)max=size;
  }
  assert.equal(max,1<<dp[N-1]);
}
console.log(JSON.stringify({fixtures:fixture.length,n,codeCellsEvaluated:checked,status:'PASS'}));
