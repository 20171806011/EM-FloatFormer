# 位数对照、逐次改写与可调参数复算程序

这份数值附录可脱离模型运行。固定的是全输入、任意轮、逐次最坏情形。[完整稿件](paper.md) 另附。无外部网络请求，无测量或训练数据。

## 一　可调参数计算

### 1.1　同一份存储中的旧观测和可改参考

下表固定旧观测的不可舍弃信息率为 0.5。设总物理位数为 B，共有 n 个等大、可独立覆盖的参考字段。一次最多翻 w 位。横向比较使用同一归一化预算 δ = nw/B。表中数字是每个总物理位可承载的可改信息位数在长块极限的上界兼可达极限。每轮都要正确，轮数不限。

| δ | 联合编码 | 专用只读区 | 单位总存储的差值 |
|---:|---:|---:|---:|
| 0.05 | 0.249465 | 0.234498 | 0.014967 |
| 0.10 | 0.387125 | 0.360964 | 0.026161 |
| 0.20 | 0.500000 | 0.485475 | 0.014525 |
| 0.25 | 0.500000 | 0.500000 | 0 |

当 δ = 0.10 时，若要保留的参考信息率为 0.37，联合编码在长块极限可行，固定半数位只读则不可行。这只比较信息与翻位，不含查表速度。

### 1.2　四窗口，参考各有四态

每条边的相位误差上限取 1/8 周。反向边由正向边取负。每个参考字段的四态可以是无效、零偏、正四分之一周、负四分之一周。

| 观测与提问 | 封存类数 | 只存观测的位数 | 加当前参考，不限翻位 | 加当前参考，每轮最多翻一位 |
|---|---:|---:|---:|---:|
| 树的三条边 | 64 | 6 | 14 | 18 |
| 六条边，均来自顶点相位差 | 128 | 7 | 15 | 19 |
| 六条边，允许独立相位 | 4096 | 12 | 20 | 24 |

这里的“六条边”是四个窗口的所有无向边。最小码本由覆盖连续相位空间得到。下面的 48 格检查只验证编码端。

### 1.3　一次真实翻位怎样改变两份证据

两个单位幅度窗口 A 与 B，参考为无效、正向、反向。用六环 000 → 001 → 011 → 111 → 110 → 100 → 000，环上依次标 0、1、2、0、1、2。任意位置都能用一步到达另两个标号。两个字段各有一个环。单窗功率的证据包含参考状态。双窗均可用时报告同相或反相，证据包含两个状态。有缺失时报告暂缺并列出缺失窗口。

| 新消息 | A 与 B 的位串 | 翻位数 | 应修改的记录 | 保持不动的记录 |
|---|---|---:|---|---|
| 安装为双正向 | 001 001 | 另计 | 初始化三条 | — |
| A 反向 | 011 001 | 1 | A 功率仅换证据、双窗相位 | B 功率与证据 |
| 重发 A 反向 | 011 001 | 0 | 空 | 全部 |
| B 无效 | 011 000 | 1 | B 功率、双窗相位 | A 功率与证据 |
| A 正向 | 001 000 | 1 | A 功率仅换证据 | B 功率、双窗暂缺与缺失原因 |
| B 正向 | 001 001 | 1 | B 功率、双窗相位 | A 功率与证据 |

从首行到末行返回同一逻辑状态。一般编码也允许返回不同的物理位串。

## 二　复算清单

可将下节的一整个代码块保存为 check.js，使用支持现代 JavaScript 的 Node.js 执行 `node check.js`。执行 `node check.js 0.25 0.10 12` 会在末尾再给一组自选参数。三个参数依次是旧观测信息率 a、归一化翻位预算 δ 和相位网格分母 m。a 在 0 和 1 之间，δ 非负，m 为 8 到 512 内的 4 的倍数。末尾表中三行依次对应树、顶点相位完全图和任意边完全图，三列依次为只算封存、不限翻位和单翻位。数值函数 inv 在 [0,1/2] 上二分求逆。

| 检查对象 | 有限范围与结果 | 可以检出的错误 |
|---|---|---|
| 81 张响应表 | 误差为 0、0.5、1 时状态数依次 291、106、41 | 只比较当下读数，遗漏变化清单 |
| 三态布局 | 180 个对齐区间，11340 个起点，69120 次异值目标检查 | 格雷顺序错位、第三态无邻居 |
| 二次幂布局 | 2、4、8、16 态，525348 次含原值的更新 | 异或列索引或原值分支错误 |
| 两个三态字段 | 全部 126 个四点集三轮闭包均为 9 点，两个三点集间有向邻接数至多 7 | 五位不可能性证明中的漏分型 |
| 四窗完全图 | 110592 组整数相位，128 个中心，最大误差 6/48 周 | 舍入选择、参考根和方向错误 |
| 四窗回路矩阵 | 20 个三阶子式的绝对值之和为 16 | 基本回路的符号或方向错误 |
| 熵界 | 20825 个分母为 48 的联合分布，最大向上残差约 4.44×10⁻¹⁶ | 变量因子二或二元熵反函数的分支错误 |

前三态布局测试同时包含若干二态字段。浮点残差随实现可有末位差异。这里只运行了 JavaScript 逻辑，没有运行神经网络或形式化证明器。有限枚举不证明连续域最优性。

## 三　脚本

```javascript
// EM-FloatFormer 任意轮修订 · 复算程序　使用标准 JavaScript
"use strict";
const text=x=>console.log(JSON.stringify(x));
const log=Math.log2;
const h=p=>p>0&&p<1?-p*log(p)-(1-p)*log(1-p):0;
const inv=s=>{let l=0,r=.5;for(let i=0;i<76;i++){const m=(l+r)/2;if(h(m)>s)r=m;else l=m}return s<=0?0:s>=1?.5:(l+r)/2}
const f=(s,d)=>{let p=inv(s),t=Math.min(d/2,p*(1-p));return p?h(t/p)*p+(1-p)*h(t/(1-p)):0}
const sep=(a,d)=>a>=1?0:(1-a)*h(Math.min(.5,d/(1-a)));
const check=(v,msg)=>{if(!v)throw Error(msg)};
const arr=n=>Array.from({length:n},(_,i)=>i);
const wt=n=>{let k=0;for(;n;n&=n-1)k++;return k};

// 两个二值字段，三值读数，冲突图最少着色
{
const ids=arr(4),rows=arr(3**4).map(t=>ids.map(i=>Math.floor(t/3**i)%3));
const pairs=[[0,1],[2,3],[0,2],[1,3]],sig=r=>pairs.map(p=>+(r[p[0]]!==r[p[1]])).join("");
const types={};for(let r of rows)(types[sig(r)]??=[]).push(r);
function chrom(G){
 let cs=[];const ok=(i,k)=>{if(i===G.length)return true;for(let j=0;j<=Math.min(k-1,1+Math.max(-1,...cs));j++){let valid=true;
 for(let p=0;p<i;p++)if(cs[p]===j&&G[i][p])valid=false;
 if(valid){cs.push(j);if(ok(i+1,k))return true;cs.pop()}}
 return false};
 for(let k=1;k<=G.length;k++)if(ok(0,k))return k;
}
let details=[],opt=[0,0,0];
for(let [s,U] of Object.entries(types)){
 let K=(s.slice(0,2)=='00'?1:2)*(s.slice(2)=='00'?1:2),nums=[0,1,2].map(t=>chrom(U.map(r=>U.map(v=>ids.some(i=>Math.abs(v[i]-r[i])>t)))));
 nums.forEach((c,i)=>opt[i]+=K*c);details.push([s,U.length,K,nums]);
}
check(opt.join(",")==="291,106,41","chromatic");text({details,opt});}
{
// Construct a mixed one-bit layout. Every element must be able to remain or change one field.
const gray=t=>t^(t>>>1);
let total=0,targets=0,blocks=0;
for(let a=1;a<=6;a++){
 for(let j=0;j+3<=32;j++){
 const ids=arr(3).map(i=>gray(j+i)<<a);
 const planes=[ids[0],ids[1],ids[2],ids[2]+1,ids[1]+1,ids[0]+1];
 const label=new Map();
 for(let l=0;l<6;l++)for(let x=0;x<(1<<(a-1));x++){
   let key=planes[l]+2*x, val=3*x+l%3;label.set(key,val)
 }
 check(label.size===3*(1<<a),'size');
 for(let i=j*(1<<a);i<(j+3)*(1<<a);i++)check(label.has(gray(i)),'order');
 for(let [z,v] of label){
  const reachable=new Set();for(let i=0;i<a+5;i++)if(label.has(z^(1<<i)))reachable.add(label.get(z^(1<<i)));
  for(let v2=0;v2<3*(1<<(a-1));v2++){
   if((v%3!==v2%3&&Math.floor(v/3)===Math.floor(v2/3))||(v%3===v2%3&&wt(Math.floor(v/3)^Math.floor(v2/3))===1)){
   targets++;check(reachable.has(v2),'miss')
   }
  }total++
 }
 blocks++
 }}
let words=0,flips=0;
for(let bits=1;bits<=4;bits++){
let k=1<<bits,decode=z=>{let s=0;for(let i=1;i<k;i++)if(z&(1<<(i-1)))s^=i;return s};
for(let z=0;z<(1<<(k-1));z++){words++;for(let val=0;val<k;val++){
 let delta=decode(z)^val;let y=delta?(z^(1<<(delta-1))):z;check(decode(y)===val&&wt(z^y)<=1,'flip');flips++
}}
}
text({blocks,total,targets,words,flips})
}
{
const rook=arr(9),N=rook.map(i=>rook.filter(j=>(i%3===j%3)!==(Math.floor(i/3)===Math.floor(j/3))));
function T(S){return rook.filter(i=>N[i].filter(j=>S.includes(j)).length>=2)}
let hist={},tests=0;
for(let x=1;x<512;x++)if(wt(x)===4){
 let A=rook.filter(i=>x>>i&1),p=T(A),q=T(p),r=T(q);
 check(r.length===9,'closure');tests++;
 let key=[p.length,q.length,r.length].join(',');hist[key]=(hist[key]||0)+1
}
let common=0;
for(let i of rook)for(let j of rook)if(i!==j)common=Math.max(common,N[i].filter(x=>N[j].includes(x)).length)
let maxBetween=-1;
for(let a=1;a<512;a++)if(wt(a)===3)for(let b=1;b<512;b++)if(wt(b)===3){
 let u=0;for(let i of rook)for(let j of N[i])if((a>>i&1)&&(b>>j&1))u++;
 maxBetween=Math.max(maxBetween,u);
}
text({tests,hist,common,maxBetween})
}
{
// The integer tests use phase units of 1/L turns.
let L=48,m=8,step=L/m,n=4,mod=x=>((x%L)+L)%L,dist=x=>Math.min(mod(x),mod(-x));
const ids=new Set;let cases=0,maxerr=0,errs=0;
for(let j=0;j<L**(n-1);j++){
 const y=[0,...arr(n-1).map(i=>Math.floor(j/L**i)%L)],s=y.reduce((a,b)=>a+b,0),scaled=y.map(t=>(n*t-s)*m),den=n*L;
 const base=scaled.map(u=>Math.floor(u/den)),rem=scaled.map((u,i)=>u-base[i]*den),k=-base.reduce((a,b)=>a+b,0);
 const ix=arr(n).sort((i,j)=>rem[j]-rem[i]||i-j);for(let i=0;i<k;i++)base[ix[i]]++;
 const c=base.map(u=>mod((u-base[0])*step));
 check(c.reduce((a,b)=>a+b,0)%(step*n)===0,'root lattice');
 ids.add(c.join('/'));let err=0;
 for(let a=1;a<n;a++)for(let b=0;b<a;b++)err=Math.max(err,dist(y[a]-y[b]-c[a]+c[b]));
 maxerr=Math.max(maxerr,err);cases++;if(err>step)errs++;
}
check(ids.size===m**(n-1)/n&&errs===0,'clique');
text({L,m,n,cases,centers:ids.size,maxerr,errs});
}
{
// K4 edges 01,02,03,12,13,23. Tree is the star at 0.
const C=[[1,-1,0,1,0,0],[1,0,-1,0,1,0],[0,1,-1,0,0,1]];
const det=(a,b,c)=>a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]);
let v=0,nz=0,subs=0;const col=i=>C.map(x=>x[i]);
for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)for(let k=j+1;k<6;k++){
 const d=Math.abs(det(col(i),col(j),col(k)));check(d<=1,"det");v+=d;nz+=+(d===1);subs++
}
check(v===16,"volume");text({subs,nz,sumAbs:v})
}
{
let it=0,max=-1e20;
for(let n=48,x=0;x<=n;x++)for(let y=0;y<=n-x;y++)for(let z=0;z<=n-x-y;z++){let w=n-x-y-z,P=[x,y,z,w].map(v=>v/n),H=P.reduce((s,p)=>s-(p?p*log(p):0),0),sm=(h((x+y)/n)+h((x+z)/n))/2,del=(y+z)/n;let e=H-sm-f(sm,del);max=Math.max(max,e);it++}
check(max<1e-10,'entropy');text({it,max});

}
// 参数复算。命令行示例：node check.js 0.5 0.1 8
function compare(a=.5,d=.1,m=8){
 check(a>=0&&a<=1&&d>=0&&Number.isFinite(d),"rate");
 check(m%4===0&&m>=8&&m<=512,"mesh");
 let joint=f(1-a,d),split=sep(a,d),p=inv(1-a);
 let cases=[(m/2)**3,m**3/4,(m/2)**6];
 return {a,d,joint,split,gap:joint-split,thresholds:[2*p*(1-p),(1-a)/2],
   m,turns:1/m,classes:cases,bits:cases.map(c=>[0,8,12].map(j=>Math.ceil(log(c))+j))};
}
for(let d of [.05,.10,.20,.25])text(compare(.5,d,8));
if(typeof process!=="undefined"&&process.argv.length>2)
 text(compare(...process.argv.slice(2,5).map(Number)));

```
