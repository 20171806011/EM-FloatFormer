<!-- Dot2API Archival Provenance -->
- **Task Label**: P4 — P4: M2 临界射线 κ∈(1/10, 2.29) 开放带收紧与动作分辨率归约
- **Dot2API Task ID**: `task_f0b8ab98b93e0438b259ccdf97174247`
- **Subagent Engine**: ChatGPT Dot (`astral-6.2`, `reasoning_effort=ultra`)
- **Base Commit**: `02bdbaa0205b185d913bc6b0fc1baaa325cc50b4`
- **Completed At (UTC)**: `2026-12-08T19:18:06.772465Z`

---

P4｜新结论只在受限模型：仿射 F(s)=s、固定动作 a=t、临界 κ=1（σ=r）下，任意可测编码/读出需要 N ≥ c r^(−6/5)[log(1/r)]^(−3/10)，所以归一化指数下界由 1/2 提高为 3/5。既有仿射构造上界为 2/3；不能由此收窄不限动作的区间或断言曲线相变。未推送。

先修正基线：旧曲线斜率 1 充分阈值 2.289981080 之后已有降低；请以固定提交 [M2 总结](https://github.com/20171806011/EM-FloatFormer/blob/885645a099e7cd806c4ecad82e83618ed1a2e664/research/m2_dec02/README.md) 的充分阈值 1.621026597 为准，不把充分条件当成精确临界。该提交的 [仿射联合密度 Fourier 界，式 (8)](https://github.com/20171806011/EM-FloatFormer/blob/885645a099e7cd806c4ecad82e83618ed1a2e664/research/m2_m3_sharp_closure/M2_SHARP.md#arbitrary-nonlinear-readers-with-regular-action-curves-affine-target) 是以下论证的输入。

条件与风险分解。设 Z 独立于 (S,V)、均匀于 [0,1]；源有有界密度和有界支撑，t 均匀、G 标准高斯且与源和种子独立。令 D=(M,seed,t,Y)，Q=Z−V，L=E(G|D,Q)，η=E L²。目标 T=Y+Q−rG。先给读者 Q，按条件方差分解，原始 Bayes MSE 等于 r²(1−η)+E Var(Q−rL|D)。由预算 ≤r²，后项 ≤r²η，且三角不等式在 L² 中给 mmse(Q|D)≤4r²η。反向给读者 S,V,t,seed,G，读数变成已知常数，均匀 Z 只取决于 N 条消息。任何 N 个重构点的平方损失至少 1/(12N²)（逐重构格用等长中心区间，后用 Jensen）。因此 η≥1/(48N²r²)。

联合密度而非仅观测边际。固定种子与信息格 m，令 w_m(q,y;t) 为 (Q,Y) 的联合次概率密度，已包含信息格的质量。若 f_m 为源密度乘该信息格指示，Fourier 变换为 exp(−r²ξ²/2) f̂_m(−tξ,ξ−ζ,ζ)（变量顺序 (ζ,ξ)）。先换切片频率，再以 −tξ 作第三频率，Jacobian |ξ|，用 |ξ|exp(−r²ξ²)≤C/r，最后 Parseval 与格子不交，得 Σ_m ∫dt dq dy|∂_y w_m|²≤C/r。Gauss score 给 L w_m=−r∂_y w_m。在 |Y|≤B₀（一个覆盖有界均值并留 1 余量的固定常数）和 |Q−E(Q|D)|≤w 上，按 m,t,y 的 Q 管宽 ≤2w，Cauchy–Schwarz 给 E[|L|; tube, |Y|≤B₀]≤C√(Nr w)。

临界闭合。可假设 N≤r⁻²，否则下界平凡，因此 η≥r²/48。取 A=√(10 log(1/r))。条件 Jensen 使 L 的双尾平方矩可由次高斯估计控制，|L|>A 的平方质量为 o(r²)；|Y|>B₀ 的平方质量也为 o(r²)（E L⁴≤E G⁴，Cauchy–Schwarz）。选 w=4rA。即使 L 与越出 Q 管有关，在 |L|≤A 上平方质量损失也仅 ≤A²·4r²η/w²=η/4。因此中央管至少装下常数倍 η，而该处 L²≤A|L|，故 η≤C A√(Nrw)=C A^(3/2)√(Nr²)。这与 η≥1/(48N²r²) 联立得 N^5 r^6 A^3≥c，即所述下界。不能擅自把 w 缩成 r√η：越管和大分数可相关，那个捷径的 5/8 不成立于此证明。

Lean 4.19.0 用 --stdin --trust=0 -DwarningAsError=true 实际核验 4 条离散代数骨架；仅标准 propext/Quot.sound。连续条件期望、Fourier 与积分为书面证明，不宣称端到端。下面给核验核心的同一源码。
```lean
import Std
namespace M2CriticalFixedAction
theorem split_square (x y : Int) : (x+y)*(x+y) = x*x + y*y + 2*x*y := by
  have h : 2*x*y = x*y+x*y := by
    calc
      2*x*y = (1+1)*x*y := rfl
      _ = x*y+x*y := by simp only [Int.add_mul,Int.one_mul]
  rw [h]
  simp only [Int.add_mul,Int.mul_add]
  rw [Int.mul_comm y x]
  omega
theorem budget_remainder (total noise cancellation remainder : Int)
    (decomp : total=noise-cancellation+remainder) (budget : total≤noise) : remainder≤cancellation := by omega
theorem product_balance (eta den up : Nat) (lo : 1 ≤ eta*den) (hi : eta*eta ≤ up) : 1 ≤ up*den*den := by
  have h₁ := Nat.mul_le_mul lo lo
  have h₂ := Nat.mul_le_mul_right den (Nat.mul_le_mul_right den hi)
  have h₃ : (eta*den)*(eta*den) = eta*eta*den*den := by ac_rfl
  rw [h₃] at h₁
  exact Nat.le_trans h₁ h₂
theorem balance_exponents (N R A C : Nat) :
    (A*A*A*N*R*R)*(C*N*N*R*R)*(C*N*N*R*R) =
      (A*A*A)*(C*C)*(N*N*N*N*N)*(R*R*R*R*R*R) := by ac_rfl
#print axioms split_square
#print axioms budget_remainder
#print axioms product_balance
#print axioms balance_exponents
end M2CriticalFixedAction
```
下一步要控制动作与 t 不再仿射时的同一噪声评分函数，或建立曲线的替代量；不能用这条受限下界断言整个 κ 带。同时没有提供完整连续的数值检验或 GitHub 成果。
