<!-- Dot2API Archival Provenance -->
- **Task Label**: P3 — P3: M9 单位阶梯能量门控自适应决策树复杂度分界与 DP 降阶
- **Dot2API Task ID**: `task_e77f8b0b27cfc885a521f267269b5e6e`
- **Subagent Engine**: ChatGPT Dot (`astral-6.2`, `reasoning_effort=ultra`)
- **Base Commit**: `bac4dc44aff45b4eb6faed6b712f3efece2d7614`
- **Completed At (UTC)**: `2026-12-08T19:17:43.178195Z`

---

P3｜闭合一个无界分离家族：精确 F(H)=H−1，D(H)=⌈log₂H⌉；不存在全模型的常数倍固定/主动上界。一般计算复杂度及全模型最大比值未解。未推送。

构造：令 H≥1，a=H(H+1)+1，b=a+H−2。每一步的增量 ≤1，距每步均加 1 的路径共少 2，故存在唯一两枚单位缺陷 1≤u≤v≤H（u=v 是一次 −1 步，其他缺陷步为 0）。令 N_i=1[u≤i]+1[v≤i]，d_i=a+i−N_i，S0=Σ(a+i)²。能量恰为 Q=S0−2a[2(H+1)−u−v]−E，其中 E=Σ_{i=1}^H N_i(2i−N_i)∈[0,2H(H+1)]⊂[0,2a)。因此令 T=S0−2a(H+1)+1，严格 Q<T 当且仅当 u+v≤H+1。所有缺陷对合法（a 大，非负约束不干预，无额外锚）。

固定下界：内部坐标 i 每个都必须查。比较缺陷多重集 {i,H+1−i} 与 {i+1,H+1−i}；仅 d_i 改变且门控答案翻转。查齐 H−1 充分。

自适应上界：令 k=⌈log₂H⌉，H=1、2 直接。H≥3 时取 m=2^(k−2)、j=H−m，读 N_j。若 0，则两缺陷都在 j 后，必不通过。若 1，则用 log₂m 次读定位位于 [j+1,H] 的 v（比较 N_i 是否为 2），再用一次 N_{H+1−v}≥1 测 u，总计≤k。若 2，则两缺陷≤j。将两者都从下方裁剪到 H+1−j=m+1，标签不变：任一个原值低于此界的对本来就通过，裁剪后仍通过。裁剪后区间 [m+1,j] 长 H−2m≤2^(k−1)，阈值仍是两端之和；所有递归需要的区间内读数可用原 N_i 完成，故 k 次足够。

下界：在 u,w 独立取 1…L（L=⌈H/2⌉）、v=H+1−w 的子域，标签是 u≤w。每次查询只比较 u 或 w，不会同时细分两者（奇数 H 在中点 u 始终已计入）。于是各叶都是矩形，此子域每问最多二支。L 个通过的对角点 (s,s) 互不能共用一个正确叶；L−1 个失败的次对角点 (s+1,s) 也互不能共用一个正确叶：矩形的交叉点改变正确标签。因此至少 2L−1 叶，给 k 下界；H=2 直接确认。对照基线固定法：https://github.com/20171806011/EM-FloatFormer/blob/bac4dc44aff45b4eb6faed6b712f3efece2d7614/research/m9_fixed_probe_dp/README.md 。

检查：独立逐步枚举 H=1…48 的 19,600 条可行路径、1,128 个枢轴，H=2…16 独立递推最小树深均等于 (H−1).bit_length()。下面附可复算递推，并附实际 Lean 的 4 条结论；决策树复合与叶覆盖的总体证明是上面的书面证明。
```python
from functools import cache
for H in range(2,17):
 @cache
 def A(S):
  if len({u+v<=H+1 for u,v in S})<=1:return 0
  def parts(i):return [tuple(p for p in S if (int(p[0]<=i)+int(p[1]<=i))==r) for r in range(3)]
  return 1+min(max(A(C) for C in P if C) for P in map(parts,range(1,H)) if all(len(C)<len(S) for C in P))
 S=tuple((u,v) for u in range(1,H+1) for v in range(u,H+1))
 assert A(S)==(H-1).bit_length()
```
```lean
import Std
namespace Defect
theorem threshold {p e a u c : Int} (ha : 0<a) (he : 0≤e) (hh : e<2*a) :
    p+2*a*u+e < p+2*a*(c+1) ↔ u≤c := by
  rw [Int.mul_add, Int.mul_one]
  constructor
  · intro h
    by_cases huc : u≤c
    · exact huc
    · have hw := Int.mul_le_mul_of_nonneg_left (show c+1≤u by omega) (show 0≤2*a by omega)
      rw [Int.mul_add,Int.mul_one] at hw
      omega
  · intro h
    have hw := Int.mul_le_mul_of_nonneg_left h (show 0≤2*a by omega)
    omega
theorem reflected_clamp {u v j c : Int} (hu : u≤j) (hv : v≤j) (h : 2*(c-j)≤c) :
    max u (c-j)+max v (c-j)≤c ↔ u+v≤c := by
  by_cases a : c-j≤u
  · rw [Int.max_eq_left a]
    by_cases b : c-j≤v
    · rw [Int.max_eq_left b]
    · rw [Int.max_eq_right (by omega)]
      omega
  · rw [Int.max_eq_right (by omega)]
    by_cases b : c-j≤v
    · rw [Int.max_eq_left b]; omega
    · rw [Int.max_eq_right (by omega)]; omega
theorem diag_cross {u v : Int} (h : u<v) : ¬ v≤u := by omega
theorem subdiag_cross {u v : Int} (h : u<v) : u+1≤v := by omega
#print axioms threshold
#print axioms reflected_clamp
#print axioms diag_cross
#print axioms subdiag_cross
end Defect

```
实际日志：
```
Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)
lean --trust=0 -DwarningAsError=true Defect.lean
'Defect.threshold' depends on axioms: [propext, Quot.sound]
'Defect.reflected_clamp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Defect.diag_cross' depends on axioms: [propext, Quot.sound]
'Defect.subdiag_cross' depends on axioms: [propext, Quot.sound]

```
建议下一步：翻找与两个单位缺陷不同的家族能否给出更大固定/主动间隙；上面的构造已经排除了常数倍的猜想，但没有证明最大间隙就是 Θ(H/log H)，也没有给一般决策树的 P/NP-hard 分界。
