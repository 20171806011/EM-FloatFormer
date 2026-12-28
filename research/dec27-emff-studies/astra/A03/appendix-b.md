# 双半窗修订的精确反例与 49,152 条转移复算

这份附录复算有序半窗定理的两个四窗例子。所有复数用实、虚两个整数表示，先在共同缩放后的高斯整数上运算。没有读取射频数据或运行模型。

## 一　构造与判据

六条边的位顺序从低到高为 01、02、03、12、13、23。等幅组中，每条边的有序对是 (1, i) 或 (i, 1)，共同除以 3。不等幅组中，每条边的有序对是 (1, −1+i) 或 (−1, 1+i)，共同除以 5。反向一律共轭。每顶点的关联边模长和不超过 1，因而各自可以实现为单位向量的 Gram 内积。

旧表提供两个模长、复平均、实点积和前半窗三角闭环。扫描 64 种选择，仅保留与全零选择的前半窗闭环相同的情形。所有更新都对一个端点的一个半窗写入正号或负号，包括同值重发。两端状态随边作证据。

| 结果 | 等幅 | 不等幅 |
|---|---:|---:|
| 可行分支的十进制掩码 | 0、7、30、52 | 0、7、25、30、42、45、51、52 |
| 原表数 | 1 | 1 |
| 另保留第二套闭环时的原表数 | 1 | 5 |
| 单独翻转根前半窗后，可区分的面板数 | 4 | 8 |
| 三个根边分支位区分的组数 | 4 | 8 |
| 面板检查数 | 1024 | 2048 |
| 逐条赋值检查数 | 16384 | 32768 |
| 需更新的边记录 | 24576 | 49152 |
| 需保持的边记录 | 73728 | 147456 |

一张表同时保留两套闭环时，“原表数”是可见表的种数，定理中的条件歧义是同一种可见表所对应的最多分支数。两者不能互换。

## 二　复算方法

将以下代码保存为 gram-check.js 后用 Node.js 执行。程序枚举每个相容原件的 256 种当前符号配置，每种检查 16 次赋值。重建使用精确的有序半窗，先由三个分支位恢复根边，再由三角闭环求其余边。代码中把位于共同缩放下的两倍复平均用于相等比较，未做浮点相位估计。

```javascript
"use strict";
const text=x=>console.log(JSON.stringify(x));
// Complex arithmetic in Gaussian integer units. For the unequal example divide A,B by 5; for equal divide by 3.
const E=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]],tr=[[0,1,2],[0,1,3],[0,2,3],[1,2,3]];
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],cj=([a,b])=>[a,-b],labs=z=>mul(z,cj(z))[0];
const at=(v,i,j)=>v[E.findIndex(([a,b])=>a===i&&b===j)];
const W=v=>tr.map(([i,j,k])=>mul(mul(at(v,i,j),at(v,j,k)),cj(at(v,i,k))));
// 两例均在整数单位下进行。W 只需前半窗对根的三角形。
const plus=([a,b],[c,d])=>[a+c,b+d];
const minus=([a,b],[c,d])=>[a-c,b-d];
const scale=([a,b],s)=>[a*s,b*s];
const key=z=>JSON.stringify(z);
function testCase(type) {
 const half = type==='equal'?3:5;
 const fixed=[],stat=new Set(),both=new Set(),outputs=new Set(),branches=new Set();
 let arrows=0,faces=0,kept=0,changed=0;
 for(let mask=0;mask<64;mask++){
  const X=E.map((_,e)=>type==='equal'?(mask>>e&1?[0,1]:[1,0]):(mask>>e&1?[-1,0]:[1,0]));
  const Y=E.map((_,e)=>type==='equal'?(mask>>e&1?[1,0]:[0,1]):(mask>>e&1?[1,1]:[-1,1]));
  const w=W(X);
  if(w.some(([re,im])=>re!==1||im!==0))continue;
  const sums=X.map((x,e)=>plus(x,Y[e])),dot=X.map((x,e)=>mul(x,cj(Y[e]))[0]);
  const old=[X.map(labs),Y.map(labs),sums,dot,w];
  const tags=X.slice(0,3).map((x,e)=>+(mul(x,cj(sums[e]))[1]>=0));
  stat.add(key(old));both.add(key(old.concat([W(Y)])));
  branches.add(key(tags));fixed.push(mask);
  const rx=[],ry=[];
  // 先依据符号恢复三条根边。枚举单位高斯整数，避免非有理的三角函数。
  for(let e=0;e<3;e++){
   const cand=[[1,0],[0,1],[-1,0],[0,-1]].filter(z=>
     labs(z)===old[0][e]&&labs(minus(sums[e],z))===old[1][e]&&
     +(mul(z,cj(sums[e]))[1]>=0)===tags[e]);
   if(cand.length!==1)throw Error("tree branch");
   rx.push(cand[0])
  }
  for(let e=3;e<6;e++){
   const [i,j]=E[e];
   rx.push(mul(mul(cj(rx[i-1]),w[e-3]),rx[j-1]));
  }
  for(let e=0;e<6;e++)ry.push(minus(sums[e],rx[e]));
  if(key([rx,ry])!==key([X,Y]))throw Error("reconstruction");
  function read(U,V,c){
   return E.map(([i,j],e)=>{
    let s=1-2*(((c>>i)^(c>>j))&1);
    let t=1-2*(((c>>(i+4))^(c>>(j+4)))&1);
    return [plus(scale(U[e],s),scale(V[e],t)),c&((1<<i)|(1<<j)|(1<<(i+4))|(1<<(j+4)))];
   })
  }
  const base=Array.from({length:256},(_,c)=>read(X,Y,c));
  const reconstructed=base.map((_,c)=>read(rx,ry,c));
  outputs.add(key(base[1].slice(0,3).map(row=>row[0])));
  for(let c=0;c<256;c++){
   if(key(base[c])!==key(reconstructed[c]))throw Error("panel");
   faces++;
   for(let j=0;j<8;j++)for(let val=0;val<=1;val++){
      const next=(c&~(1<<j))|(val<<j);
      const panel=reconstructed[c].slice();
      for(let e=0;e<6;e++){
       const need=key(base[c][e])!==key(base[next][e]);
       const edit=next!==c&&E[e].includes(j%4);
       if(need!==edit)throw Error("wrong edit list");
       if(edit){panel[e]=reconstructed[next][e];changed++}
       else kept++;
      }
      if(key(panel)!==key(base[next]))throw Error("update");
      arrows++
   }
  }
 }
 if(stat.size!==1||fixed.length!==branches.size||fixed.length!==outputs.size||
    fixed.length!==(type==='equal'?4:8))throw Error("collision");
 return {type,scale:half,masks:fixed,oldGroups:stat.size,afterFlip:outputs.size,
         treeTags:branches.size,alsoW1:both.size,faces,arrows,changed,kept};
}
text(testCase("equal"));
text(testCase("unequal"));
```

[其余组合检查与参数计算](appendix-a.md)
