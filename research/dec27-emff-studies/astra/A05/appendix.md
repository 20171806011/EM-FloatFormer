# 未标注波形、物理后验与延迟查询的复算附录

本页配合中文研究稿使用。以下是可执行的有限数学检验，不含模型权重、数据集、接收机实测或硬件性能主张。三个代码块按顺序放在同一 JavaScript 环境中运行即可。支持 BigInt 的 Node.js 或现代浏览器均可，不需要依赖包或网络。

## 1　未标注观测能否决定后验

设 M 为奇数，每个独立相位对的间隔记为 dᵢ。观测相位为 dᵢθ 加独立误差，误差在圆周上相对于均匀分布的密度为 1 + 2cᵢ cos(t)，各 cᵢ 未知且在 (0, 1/2) 内。θ 在 M 个等距点上。早期上下文给定 θ 后与未来误差独立。

遍历每个符号向量 s∈{−1,0,1}ᵐ。把行向量 |s| 分到余数 s·d mod M 对应的矩阵 A_f。频率 f 的后验矩消去未知正增益，当且仅当它有代表且叠放 A₀ 与 A_f 后追加一列「上段零、下段一」能使秩增加。后者等价于不存在一个增益对数改变量，使 A₀ 下的变化全为零且 A_f 下的变化全为一。这里量化所有可能的早期上下文分布。A₀ 满列秩是所有增益在所有先验下都可辨认的判据。

程序中 missing 为未覆盖的频率，ambiguous 为已覆盖但存在等观测异后验反例的频率，gainRank 为 A₀ 的秩。只列共轭对中的正代表。矩阵消元全程使用 BigInt。间隔、模数、循环计数在此处的固定小实例上使用精确整数范围内的 Number。

```javascript
// Node.js 18+ 或支持 BigInt 的现代浏览器控制台。全部矩阵秩均为有理数域上的秩。
function gcd(x,y) {
    x=x<0n?-x:x; y=y<0n?-y:y;
    while(y){[x,y]=[y,x%y]}
    return x
}
function rank(rows){
    const a=rows.map(r=>r.map(x=>BigInt(x)));
    const m=a.length,n=a[0].length;
    let r=0;
    for(let j=0;j<n&&r<m;j++){
        let k=r;
        while(k<m&&a[k][j]===0n) k++;
        if(k===m) continue;
        [a[k],a[r]]=[a[r],a[k]];
        for(let i=r+1;i<m;i++){
            const u=a[i][j],v=a[r][j];
            if(u===0n) continue;
            const d=gcd(u,v);
            for(let l=j;l<n;l++) a[i][l]=a[i][l]*(v/d)-a[r][l]*(u/d);
            const h=a[i].reduce(gcd,0n);
            if(h>1n) a[i]=a[i].map(x=>x/h);
        }
        r++;
    }
    return r
}
function groups(d,M){
    const a=Array.from({length:M},()=>[]);
    for(let t=0;t<3**d.length;t++){
        const s=d.map((_,i)=>Math.floor(t/(3**i))%3-1);
        const f=s.reduce((x,y,i)=>x+y*d[i],0);
        a[(f%M+M)%M].push(s.map(Math.abs));
    }
    return a;
}
function examine(d,M){
    const a=groups(d,M),missing=[],ambiguous=[];
    const g=a[0].map(x=>x.concat(0));
    for(let f=1;f<=Math.floor(M/2);f++){
        if(!a[f].length){ missing.push(f); continue; }
        const aug=g.concat(a[f].map(x=>x.concat(1)));
        if(rank(aug)===rank(a[0].concat(a[f]))) ambiguous.push(f);
    }
    return {missing,ambiguous,gainRank:rank(a[0])};
}
function extra(d,r){
    const M=3**d,base=Array.from({length:d},(_,j)=>3**j);
    let count=0,first=null,firstAll=null;
    function rec(b,lo){
        if(b.length<r){
            for(let j=lo;j<=Math.floor(M/2);j++) rec(b.concat(j),j);
            return;
        }
        const test=examine(base.concat(b),M);
        if(!test.missing.length && !test.ambiguous.length){
            count++;
            if(!first) first=b;
            if(test.gainRank===d+r&&!firstAll) firstAll=b;
        }
    }
    rec([],0);
    return {d,r,count,first,firstAll};
}
for(const d of [[1,3],[1,1,3],[1,2,3],[1,1,1,3]]) console.log(d,examine(d,9));
for(const [d,r] of [[1,1],[1,2],[2,1],[2,2],[3,1],[3,2],[4,1],[4,2]]) console.log(extra(d,r));
```

**九相位复核值**

| 间隔 | 未覆盖 | 已覆盖但有歧义 | 零频秩 / 列数 |
|---|---|---|---|
| 1, 3 | 无 | 1, 2, 3, 4 | 0 / 2 |
| 1, 1, 3 | 无 | 3, 4 | 1 / 3 |
| 1, 2, 3 | 无 | 无 | 1 / 3 |
| 1, 1, 1, 3 | 无 | 无 | 4 / 4 |

**固定基本间隔为 1, 3, …, 3ᵈ⁻¹ 时的穷举**　模数 M = 3ᵈ。新增 r 个间隔，可重复且顺序无关。把相反数视为同一选择，因为对该路复共轭即可互换。余数 0 代表正间隔 M。计数列为可唯一恢复后验的新增间隔多重集合数，不是训练成功率。

| d | r | 计数 | 一组可行新增间隔 |
|---|---|---|---|
| 1 | 1 | 1 | 1 |
| 1 | 2 | 2 | 0, 1 |
| 2 | 1 | 2 | 2 |
| 2 | 2 | 11 | 0, 2 |
| 3 | 1 | 0 | 无 |
| 3 | 2 | 74 | 1, 4 |
| 4 | 1 | 0 | 无 |
| 4 | 2 | 589 | 1, 13 |

## 2　一比特瓶颈与权重临界点

上下文 (A,B) 均匀取 (−,−)、(−,+)、(+,−)、(+,+)。损失的两个非常量预测坐标分别为 √α A、√β B，α = λ₁/1296。第二项用间隔乘积时 β = λ₂/5184，用直接间隔时 β = λ₂/576。各头的噪声底已扣除。以下枚举固定最后一条记录编码为 0 的所有分区，覆盖交换码字名称后的所有确定性一比特编码。mask 3 保留 A，mask 5 保留 B。程序给出以 1/103680 为单位的 α、β、两条轴对应的最优风险之差的绝对值，以及最优分区。

```javascript
// 风险采用共同分母 103680。所有中间数均为精确整数。
function cuts(){
    const H=[[-1,-1],[-1,1],[1,-1],[1,1]];
    function retainedTimesThree(mask,j){
        let k=0,s=0;
        for(let i=0;i<4;i++) if(mask>>i&1){k++;s+=H[i][j]}
        return k?3*s*s/(k*(4-k)):0;
    }
    // 每行给出 (类型,lambda1*20,lambda2*20,第二头阶数)
    for(const [name,l1,l2,q] of [['equal',5,5,2], ['tie',2,8,2], ['weighted',1,9,2], ['direct',5,5,1]]){
        const a=4*l1, b=l2*(q===2?1:9);
        // 103680*lambda_1/1296=4*l1, 103680*lambda_2/5184=l2
        const vals=[];
        for(let mask=0;mask<=7;mask++){
            const x=retainedTimesThree(mask,0),y=retainedTimesThree(mask,1);
            vals.push({mask,x,y,score:a*(3-x)+b*(3-y)});
        }
        const best=Math.min(...vals.map(v=>v.score));
        if(best!==3*Math.min(a,b)) throw new Error(name);
        console.log(name,a,b,Math.abs(a-b),vals.filter(v=>v.score===best).map(v=>v.mask));
    }
}
cuts();
```

| 配置 | 103680 α | 103680 β | 103680 倍风险差 | 最优 mask |
|---|---|---|---|---|
| equal | 20 | 5 | 15 | 3 |
| tie | 8 | 8 | 0 | 3, 5 |
| weighted | 4 | 9 | 5 | 5 |
| direct | 20 | 45 | 25 | 5 |

## 3　新增观测如何消除全部增益的不确定性

依次选取额外各间隔的三进制低位。对每个非零新增符号向量 w 及其相反数只保留一个代表。相应的基本符号由余数 −w·a 唯一决定。每一步要求零频矩阵新的一列与已有列线性无关。代码还逐行检验最终频率和是 M 的倍数。rank 为输出矩阵的精确秩。

```javascript
// 与上文 rank 合用。逐个低位选三进制数字，验证全噪声参数的构造。
function design(d,r){
    const words=[];
    for(let n=1;n<3**r;n++){
        const w=Array.from({length:r},(_,i)=>[0,1,-1][Math.floor(n/3**i)%3]);
        if(w.find(t=>t!==0)===1) words.push(w);
    }
    if(words.length<d+r) return null;
    let A=words.map(w=>w.map(Math.abs)),lags=Array(r).fill(0),prefix=words.map(()=>0);
    for(let j=0;j<d;j++){
        let found=false;
        for(let t=0;t<3**r;t++){
            const b=lags.map((a,i)=>a+3**j*(Math.floor(t/3**i)%3));
            const v=words.map((w,k)=>{
                const p=(-w.reduce((z,x,i)=>z+x*b[i],0)-prefix[k])/(3**j);
                if(!Number.isSafeInteger(p)) throw new Error('carry');
                return (p%3+4)%3-1;
            });
            const T=A.map((a,k)=>a.concat(Math.abs(v[k])));
            if(rank(T)===j+r+1){
                A=T; lags=b; prefix=prefix.map((x,k)=>x+v[k]*3**j); found=true; break;
            }
        }
        if(!found) throw new Error('no independent column');
    }
    for(let k=0;k<words.length;k++){
        const x=words[k].reduce((z,t,i)=>z+t*lags[i],prefix[k]);
        if(x%(3**d)!==0) throw new Error('closure');
    }
    return {d,r,lags,rank:rank(A)};
}
for(const [d,r] of [[1,2],[2,2],[3,3],[4,3],[10,3],[16,4]]) console.log(design(d,r));
```

| d | r | 新增间隔 | 秩 |
|---|---|---|---|
| 1 | 2 | 1, 1 | 3 |
| 2 | 2 | 1, 1 | 4 |
| 3 | 3 | 10, 1, 9 | 6 |
| 4 | 3 | 10, 1, 9 | 7 |
| 10 | 3 | 13861, 27055, 7380 | 13 |
| 16 | 4 | 545302, 4810024, 7380, 5373459 | 20 |

第三项只检验零频矩阵的构造。大间隔可能超过设备的相干时间，矩阵满秩也不能保证少量样本下的稳定性。第一项的完整枚举随维数呈指数增长，勿直接对第三项的大实例调用。
