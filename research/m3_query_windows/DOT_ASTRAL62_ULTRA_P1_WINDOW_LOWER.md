<!-- Dot2API Archival Provenance -->
- **Task Label**: P1 — P1: M3 连续题窗半宽相变匹配下界与最大容忍窗宽
- **Dot2API Task ID**: `task_2cdacc402146dc096d8ab7f940a67abc`
- **Subagent Engine**: ChatGPT Dot (`astral-6.2`, `reasoning_effort=ultra`)
- **Base Commit**: `d709ba8abcfcd1bc79992ecb5ef4c284a0170088`
- **Completed At (UTC)**: `2026-12-08T19:15:18.422592Z`

---

P1｜新的受限闭合：旧八字段编码器若沿用近零窗的感测动作，半宽 r/H 的量级不能靠更好的读出放宽。未取得一般最优协议的相变；未推送 GitHub。

模型：沿用 d709ba8 与 445ce66。取一个原模型允许的先验：S,V 独立均匀于 [0,L]（L=ln 2），Z 独立均匀于 [0,1]。固定公开的旧八字段编码器（不重编格子或增加字段）。对窗口近零处的 t，如果该题的动作 a(M,t)≤σ/H（特别包括旧动作 a=0），任意可测读出都有 MSE≥c t²H²，c>0 绝对。这里 H=4Kδ、g=δ(1−σ)，在原 K 下 H≍B^(1/3)。于是这种架构若要满足逐题 ε=r²，必须 ρ=O(r/H)=O(ε^(5/12)log^(−1/6)(1/ε))。d709ba8 的构造给同阶充分条件。该必要条件不外推到重编码或任意大动作。

证明：改坐标 u=F(s)，其在 [1,2+L] 上的密度至少 1/(3L)。单独固定 v,z；考虑任一个完整 u 锚区间 [u_A,u_A+H)。记 u′=u−u_A、z′=z−z_A、G=Kg、m=⌊K/2⌋、A=mg。旧码对 X=u′−z′ 存储 floor(floor(X/g)/K) 与 X 除以 g 的量化余数，另外的 v,z 字段同一锚下不随 u′ 改变。选 b=z′+G ceil(−z′/G)；则 b∈[0,G)，且 b+G≤H。令 u′ 在 [b,b+A)；点 u′ 与 u′+A 位于同一 G 块，细余数相同（平移 m 个 g），粗商相同（2m≤K）。八字段全部相同；两区间不重叠。目标差正好 tA。均值差至多 a A/2，因为 F′≥2；假设 a≤σ/H、A≤H/8，故均值差≤σ/16。两个等方差高斯密度的重叠量 α≥2Φ(−1/32)，为绝对常数。由 (f−T)²+(f−T′)²≥(T−T′)²/2，用较小密度积分，得到两状态的风险和至少 α(tA)²/2；包括随机读出。每个完整锚至少有长度 A 的原像参与配对，A≥H/24（K≥2、σ≤1/2）。完整锚数至少 (1+L)/(2H)。在两条配对区间用 u 密度下界，再对 v,z 积分，得到 c t²H²。源分布固定为均匀 s 而非选依赖 r 的离散点，避免仅证点态失败。

这解释了为何在旧近窗小动作下必须换编码或改动作，而不只是改提示/译码。任意协议仍有 11/12 下界，构造侧给 min(1,max(B^(1/3),sqrt(Bρ/r)))·O(r⁻²)，并在含 [0,65536σ] 与远题 1 时有首项 1。旧宽云证明的关键排除只能从 ρ min(x,σ) ≲ r 推出；ρ≪σ 时该式甚至允许 x≫σ，不能直接推出中段匹配。一般临界宽度与对数夹缝尚未解。

校验：Lean 4.19 实际以 --trust=0 -DwarningAsError=true 验证以下四个整数骨架，均仅标准公理；实数高斯重叠与连续测度拼接是以上书面证明。Python 完成 12,240 组精确有理区间/码字条件检查。代码和实跑日志如下。

Collision.lean
```lean
import Std
namespace M3Collision
theorem pair_integrand (y a b : Int) :
    (a-b)*(a-b) ≤ 2*((y-a)*(y-a)+(y-b)*(y-b)) := by
  let x := y-a
  let z := y-b
  have he : a-b = z-x := by dsimp [x,z]; omega
  rw [he]
  change (z-x)*(z-x) ≤ 2*(x*x+z*z)
  have h := Int.mul_nonneg (a:=z+x) (b:=z+x)
  have hn : 0 ≤ (z+x)*(z+x) := by
    by_cases hp : 0≤z+x
    · exact h hp hp
    · have hh := Int.mul_nonneg (a:= -(z+x)) (b:= -(z+x)) (by omega) (by omega)
      simpa [Int.neg_mul_neg] using hh
  simp only [Int.add_mul,Int.mul_add] at hn
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm x z]
  rw [Int.mul_comm x z] at hn
  omega

theorem half_digits {k m : Nat} (hk : 2≤k)
    (hm : 2*m ≤ k) (hp : k ≤ 2*m+1) : k ≤ 3*m := by omega

theorem cell_guard {k m i : Nat} (hm : 2*m≤k) (hi : i<m) :
    i<k ∧ i+m<k := by omega

theorem block_inside {b G H : Int} (hb : 0≤b) (hb' : b<G)
    (hG : 2*G≤H) : 0≤b ∧ b+G≤H := by omega

#print axioms pair_integrand
#print axioms half_digits
#print axioms cell_guard
#print axioms block_inside
end M3Collision

```
LEAN_CHECK.txt
```
Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)
lean --trust=0 -DwarningAsError=true Collision.lean
'M3Collision.pair_integrand' depends on axioms: [propext, Quot.sound]
'M3Collision.half_digits' depends on axioms: [propext, Quot.sound]
'M3Collision.cell_guard' depends on axioms: [propext, Classical.choice, Quot.sound]
'M3Collision.block_inside' depends on axioms: [propext, Classical.choice, Quot.sound]

```
audit.py
```python
from fractions import Fraction as Q
from itertools import product
n=0
for K, j, v, e in product(range(2,18), range(1,6), range(17), range(9)):
    H=4*K; g=1-Q(1,2*j)
    G=K*g
    zp=Q(v*H,17); b=zp+((-zp)//G)*G
    if b<0:
        b+=G
    assert 0<=b<G and b+G<=H
    m=K//2; A=m*g
    up=b+Q(2*e+1,18)*A
    lo=(up-zp)//g; hi=(up+A-zp)//g
    assert lo//K==hi//K and hi-lo==m
    assert up-zp-lo*g == up+A-zp-hi*g
    assert Q(H,24)<=A<=Q(H,8)
    n+=1
print(n)

```
CHECKS.txt：12240。
