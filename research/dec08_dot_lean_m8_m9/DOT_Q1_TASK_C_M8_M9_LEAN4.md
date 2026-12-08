<!-- Dot2API Archival Provenance -->
- **Task**: Q1 / Task C — Q1 (Task C): P2(M8) 降星族 r-轮批处理精确律 与 P3(M9) 单位阶梯能量门控指数分离 的 Lean 4.19 形式化 + Python 穷举验证
- **Dot2API Task ID**: `task_948d8552642c9fe58d788239cc8e03a7`
- **Subagent Engine**: ChatGPT Dot (`astral-6.2`, `reasoning_effort=ultra`)
- **Target Branch**: `research/dec08-dot-task-c-m8-m9-lean4`
- **Base Commit**: `97cf4383f1f8b99faee10fd192bc2e511b6cb3ea`
- **Completed At (UTC)**: `2026-12-08T21:38:07.917723Z`

---

# Q1／Task C：降星族批次精确律与单位阶梯能量门控
**两项有界模型结论成立。** 下面给出完整自包含源码与实跑日志。固定公开来源：[M8 P2 定稿](https://github.com/20171806011/EM-FloatFormer/blob/97cf4383f1f8b99faee10fd192bc2e511b6cb3ea/research/m8_randomized_audit/DOT_ASTRAL62_ULTRA_P2_RAND_BATCHES.md)、[M9 P3 定稿](https://github.com/20171806011/EM-FloatFormer/blob/830b06091297d618c6211ec4bff63cc36d635257/research/m9_energy_decisions/DOT_ASTRAL62_ULTRA_P3_ADAPTIVE_TREE.md)。本次只回传只读结果及可复现代码，未修改、提交或推送任何仓库。

## M8：r 批的 exact frontier（非空 n≥1，r≥1，e≥0）
模型是 k=2 降星族对应的有限 Boolean 检验：最多两项 dirty，只有两点成星边为正例；一批的所有读数在下批选择前同时返回。固定一批需查询所有非孤立顶点（若漏 v，用相邻端点 u 的单 dirty 和边 {u,v} 区分），故 n 颗叶数 1…n 的星 W₁(n)=n(n+3)/2；空图 W_r(0)=0。
对于首批 B，精确预算为 |B|+max(W_{r−1}(G−B), max_{v∈B} |N(v)\B|)。理由：全清把 B 删掉；只有一个 dirty v 时，所有未查邻点都必须读（它们中任一点的额外 dirty 与“没有”结论不同），一次批量足够；两个 dirty 时已可判。对星族可把首批调整为只查中心，预算不增加：
1. 一个已查中心的同星叶若也在首批，就撤叶；新全清分支中它是孤点，dirty 中心分支增加一次，已由首批节省补偿。
2. 若某星的叶全在首批但中心不在，换成只查中心；全清都删掉该星的边；dirty 分支代价从 1 到叶数，恰由省掉的叶数−1 补偿。
3. 若只查了一些叶但没查中心，则撤掉这些叶。全清剩余图中仍有代表叶：将重新出现的叶与该代表一起在同批询问，把它们的 OR 当作原代表叶结果。若读到两片 dirty 而没有 dirty 中心，不会误成正边；若中心也 dirty，预算至多两项正好保证对应正边。额外成本至多撤掉的叶数，其余可能 dirty 的首批顶点邻集不增。故可还原原算法，且批数不增。
选 n−s 个中心且留下 s 颗星，最优可移走最大的：残余任何 s 星的叶数按序不少于 1…s，故至少为 W_{r−1}(s)；若最大中心未移，剩余星还至少需要 n+1 次（单星查询中心加所有叶的 adversary）；若它移走而首批非空，则它贡献最大邻数 n。于是
W_r(n)=min_{0≤s≤n}[n−s+max(n,W_{r−1}(s))]。
对 e 固定，候选 s 满足 budget 当且仅当 n≤s+e+1 且 W_{r−1}(s)≤s+e+1。令 F_r(e) 为这种 n 的最大值，就有 F_r=F_{r−1}+e+1；空图把 s=0 正常包含进去。F₁(e) 是 s(s+1)≤2(e+1) 的最大整数 s，等于 floor((sqrt(8e+9)−1)/2)，用 Nat.sqrt 免浮点。e=0 得 F_r(0)=r，所以 n+1 的最坏读取预算恰需 n 批。**Lean 核验的是确切递推至整数闭式，以及 n 批结论；通用图首批等式、星叶正规化和这一步图模型接入为书面推导，另有独立全子集/原始 transcript DP 核验，不冒称同闭式已经端到端形式化图策略。**

## M9：同一旧端点、同一单位步长约束，固定 H−1 vs 主动 ceil(log₂H)
H≥1，a=H(H+1)+1，另一已知端点 b=a+H−2。合法整数路径每步增量 ∈{−1,0,1} 且非负；相对每步 +1，累加缺陷恰有两单位。同一步 −1 计两单位。首、次达到累积 1、2 的位置 u,v 由路径唯一决定，1≤u≤v≤H；反向对任一有序缺陷对，d_i=a+i−N_i，N_i=1[u≤i]+1[v≤i]，满足同一端点和合法约束。N_i∈{0,1,2}，查询 d_i 与查询 N_i 可相互换算，不是额外信息。 
S0=Σ(a+i)²（i=1…H），E=ΣN_i(2i−N_i)。展开得 Q=S0−2a[2(H+1)−u−v]−E；每项 0≤N_i(2i−N_i)≤4i−1，故 0≤E≤2H(H+1)−H<2H(H+1)（也 <2a）。若需实际最紧 E 上界，H≥2 时逐点最大在 N₁=1、N_i=2 (i≥2) 同时达到，取 u=1,v=2，Emax=1+2H(H−1)；这条附注为书面检查，不借来增强 formal scope。取整数门 T=S0−2a(H+1)+1，u+v≤H+1 时 Q≤T−1；否则 Q≥T，故 strict Q<T 当且仅当 u+v≤H+1。
**固定探针。** 对每个 i∈{1,…,H−1}，对比缺陷多重集 {i,H+1−i}、{i+1,H+1−i}，仅 d_i 变、门标签翻转，i 必须查。查全部内部点足够，端点已知。 
**主动树。** 借反射写 w=H+1−v。取矩形 u∈[1,⌊H/2⌋+1]、w∈[1,⌈H/2⌉]，保证 u≤v，标签是 u≤w。原探针在此域只会切一个轴，所以每个叶在此限制上是矩形，一问至多两非空枝。每个通过对角 (j,j) 与同类其余对角不可能共正确矩形（交叉点错误），每个不通过次对角 (j+1,j) 同理；两类当然不能共叶。该集合正好给 H 个强制区分的叶（奇偶两种均包括 H=1,2），故最坏深度 k 必须 H≤2^k。Lean 对同一模型另建一个交替 H 点的列表论证，下界无需援引实数。
上界令 k=ceil(log₂H)。H=1,2 直接。其余取 m=2^(k−2) 和 j=H−m。读 N_j：0 则必不通过；1 则在右侧二分找 v，最后读 N_{H+1−v} 检查 u；2 则把两缺陷从左裁剪到 m+1，有关阈值的真假保持，裁后区间长度 H−2m≤2^(k−1)，递归。故精确 D(H)=ceil(log₂H)。H=1 两种成本都是 0。**Lean 核查路径↔有序缺陷对、能量身份/严格余量/门等价、每个内部点必要且全查充分，并构建和下界实际 ternary 读数的 depth-k 决策树（DT.publicExact）；用自然数的 H≤2^k 表达，不声称覆盖其他端点/阈值。**
独立 Python 对 M8 逐枚举小图所有带标首批，另在 n≤3 直接用 dirty 响应 transcript 做 minimax；对 M9 没有使用构造树来给答案，而是枚举全部 5,984 物理路径、496 个固定枢轴对和 328,016 个精确树状态（H=1…32），并对照闭式。

## 复现
用 Lean 4.19.0，`lean --trust=0 -DwarningAsError=true M8StarBatchExact.lean`、`lean --trust=0 -DwarningAsError=true M9UnitStepSeparation.lean`，再跑 `python3 audit.py`。主审重新以这两个最终文件名执行过。以下是完整正文与输出，无自定义公理。

### M8StarBatchExact.lean
```lean
import Std
namespace Stars
/-- Minimum of f on the inclusive interval 0,...,k. -/
def bmin (f : Nat → Nat) : Nat → Nat
| 0 => f 0
| k+1 => min (bmin f k) (f (k+1))

theorem bmin_le_iff (f : Nat → Nat) (k c : Nat) :
    bmin f k ≤ c ↔ ∃ s, s ≤ k ∧ f s ≤ c := by
  induction k with
  | zero => simp [bmin]
  | succ k ih =>
    have hh : min (bmin f k) (f (k+1)) ≤ c ↔ bmin f k ≤ c ∨ f (k+1) ≤ c := by omega
    rw [bmin, hh, ih]
    constructor
    · rintro (⟨s,hs,h⟩ | h)
      · exact ⟨s,by omega,h⟩
      · exact ⟨k+1,by omega,h⟩
    · rintro ⟨s,hs,h⟩
      by_cases hs' : s ≤ k
      · exact Or.inl ⟨s,hs',h⟩
      · have heq : s = k+1 := by omega
        exact Or.inr (heq ▸ h)

def step (f : Nat → Nat) (n : Nat) :=
  bmin (fun s => n-s + max n (f s)) n
/-- W t n means W_(t+1)(n). -/
def W : Nat → Nat → Nat
| 0, n => n*(n+3)/2
| t+1, n => step (W t) n

theorem zeroSize (t : Nat) : W t 0 = 0 := by
  induction t with
  | zero => decide
  | succ t ih => simp [W, step, bmin, ih]

theorem step_capacity (f : Nat → Nat) (e cap n : Nat)
    (ih : ∀ s, f s ≤ s+1+e ↔ s ≤ cap) :
    step f n ≤ n+1+e ↔ n ≤ cap+(e+1) := by
  simp only [step, bmin_le_iff]
  constructor
  · rintro ⟨s,hs,h⟩
    have ha := Nat.le_max_left n (f s)
    have hb := Nat.le_max_right n (f s)
    have hc := (ih s).1 (by omega)
    omega
  · intro h
    let s := min n cap
    have hs : s ≤ n := Nat.min_le_left _ _
    have hc : s ≤ cap := Nat.min_le_right _ _
    have hf := (ih s).2 hc
    have hgap : n ≤ s+(e+1) := by
      dsimp [s]; omega
    refine ⟨s,hs,?_⟩
    omega

/-- Independent floor square root via the largest admissible integer. -/
def isqrtUpTo (x : Nat) : Nat → Nat
| 0 => 0
| k+1 => if (k+1)*(k+1) ≤ x then k+1 else isqrtUpTo x k

theorem isqrtUpTo_iff (x k t : Nat) :
    t ≤ isqrtUpTo x k ↔ t ≤ k ∧ t*t ≤ x := by
  induction k with
  | zero => simp [isqrtUpTo]; intro h; simp [h]
  | succ k ih =>
    rw [isqrtUpTo]
    split <;> rename_i h
    · constructor
      · intro ht; exact ⟨ht,Nat.le_trans (Nat.mul_le_mul ht ht) h⟩
      · exact And.left
    · rw [ih]
      constructor
      · omega
      · rintro ⟨ht,ht2⟩
        have ha : t ≤ k := by
          by_cases hx : t ≤ k
          · exact hx
          · have he : t=k+1 := by omega
            subst t
            exact False.elim (h ht2)
        exact ⟨ha,ht2⟩

def isqrt (x : Nat) := isqrtUpTo x x
theorem isqrt_spec (x t : Nat) : t ≤ isqrt x ↔ t*t ≤ x := by
  rw [isqrt, isqrtUpTo_iff]
  constructor
  · exact And.right
  · intro h
    cases t with
    | zero => exact ⟨by omega, h⟩
    | succ k =>
      have ht := Nat.mul_le_mul_left (k+1) (show 1≤k+1 by omega)
      simp only [Nat.mul_one] at ht
      exact ⟨by omega,h⟩

def baseCap (e : Nat) := (isqrt (8*e+9)-1)/2

theorem evenNumerator (n : Nat) : ∃ k, n*(n+3)=2*k := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k+n+2,?_⟩
    rw [Nat.succ_mul, show n+1+3 = (n+3)+1 by omega, Nat.mul_add, hk, Nat.mul_one]
    omega

theorem base_iff (e n : Nat) : W 0 n ≤ n+1+e ↔ n ≤ baseCap e := by
  have hone : 1 ≤ isqrt (8*e+9) := (isqrt_spec _ _).2 (by omega)
  have hodd := isqrt_spec (8*e+9) (2*n+1)
  have hmul : (2*n+1)*(2*n+1) = 4*(n*n)+4*n+1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    simp only [Nat.mul_assoc, Nat.mul_left_comm n 2]
    omega
  have hmul2 : n*(n+3) = n*n+3*n := by
    simp only [Nat.mul_add, Nat.mul_comm n 3]
  rw [hmul] at hodd
  change n*(n+3)/2 ≤ n+1+e ↔ n ≤ (isqrt (8*e+9)-1)/2
  obtain ⟨k,hk⟩ := evenNumerator n
  rw [hmul2] at hk
  rw [hmul2]
  constructor
  · intro ha
    have hc : 4*(n*n)+4*n+1 ≤ 8*e+9 := by omega
    have hb := hodd.2 hc
    omega
  · intro ha
    have hb : 2*n+1 ≤ isqrt (8*e+9) := by omega
    have hc := hodd.1 hb
    omega

theorem capacity (t e n : Nat) :
    W t n ≤ n+1+e ↔ n ≤ t*(e+1)+baseCap e := by
  induction t generalizing n with
  | zero => simpa only [Nat.zero_mul,Nat.zero_add] using base_iff e n
  | succ t ih =>
    rw [W, step_capacity _ _ _ _ ih, Nat.succ_mul]
    omega

theorem baseCap_zero : baseCap 0 = 1 := by decide
theorem exactRounds (t n : Nat) : W t n ≤ n+1 ↔ n ≤ t+1 := by
  simpa [baseCap_zero] using capacity t 0 n

#print axioms capacity
#print axioms exactRounds
end Stars
```

### M9UnitStepSeparation.lean
```lean
import Std
namespace Defects
def psum (f : Nat → Int) : Nat → Int
| 0 => 0
| h+1 => psum f h + f (h+1)

def hit (u i : Nat) : Int := if u ≤ i then 1 else 0
def N (u v i : Nat) : Int := hit u i + hit v i
def d (a : Int) (u v i : Nat) := a+(i:Int)-N u v i
def E (u v h : Nat) := psum (fun i => N u v i*(2*(i:Int)-N u v i)) h
def sq (x : Int) := x*x
def S0 (a : Int) (h : Nat) := sq a + psum (fun i => sq (a+(i:Int))) h
def Q (a : Int) (u v h : Nat) := sq a + psum (fun i => sq (d a u v i)) h

theorem prefix_add (f g : Nat → Int) (h : Nat) :
  psum (fun i => f i+g i) h = psum f h + psum g h := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [psum, ih]; omega

theorem prefix_hit (u h : Nat) (hu : 1≤u) :
    psum (hit u) h = max 0 ((h:Int)+1-(u:Int)) := by
  induction h with
  | zero => simp only [psum]; omega
  | succ h ih =>
    simp only [psum, ih, hit, Int.natCast_succ]
    split <;> omega

theorem prefix_N (u v h : Nat) (hu : 1≤u) (hv : 1≤v) (hu' : u≤h) (hv' : v≤h) :
  psum (N u v) h = 2*((h:Int)+1)-(u:Int)-(v:Int) := by
  unfold N
  rw [prefix_add,prefix_hit _ _ hu,prefix_hit _ _ hv]
  omega

theorem term (a i q : Int) :
  (a+i-q)*(a+i-q)=(a+i)*(a+i)-2*a*q-q*(2*i-q) := by
  simp only [Int.sub_mul,Int.add_mul,Int.mul_sub,Int.mul_add,Int.mul_assoc,
    Int.mul_comm q a,Int.mul_comm q i,Int.mul_left_comm q 2]; omega

theorem identityGeneral (a : Int) (u v h : Nat) :
  Q a u v h = S0 a h - 2*a*psum (N u v) h-E u v h := by
  induction h with
  | zero => simp [Q,S0,psum,E]
  | succ h ih =>
    simp only [Q,S0,E,psum] at ih ⊢
    rw [show sq (d a u v (h+1)) = sq (a+((h+1:Nat):Int))-2*a*N u v (h+1)-
        N u v (h+1)*(2*((h+1:Nat):Int)-N u v (h+1)) from term _ _ _]
    rw [Int.mul_add]
    omega

theorem energyIdentity (a : Int) (u v h : Nat) (hu : 1≤u) (hv : 1≤v) (hu' : u≤h) (hv' : v≤h) :
  Q a u v h = S0 a h - 2*a*(2*((h:Int)+1)-(u:Int)-(v:Int))-E u v h := by
  rw [identityGeneral, prefix_N _ _ _ hu hv hu' hv']

theorem errTerm (u v i : Nat) (hi : 1≤i) :
  0 ≤ N u v i*(2*(i:Int)-N u v i) ∧
  N u v i*(2*(i:Int)-N u v i) ≤ 4*(i:Int)-1 := by
  have hn : N u v i = 0 ∨ N u v i = 1 ∨ N u v i = 2 := by
    simp only [N, hit]; split <;> split <;> decide
  rcases hn with h|h|h <;> rw [h] <;> omega

theorem energyBounds (u v h : Nat) : 0≤E u v h ∧
    E u v h ≤ 2*(h:Int)*((h:Int)+1)-(h:Int) := by
  induction h with
  | zero => simp [E,psum]
  | succ h ih =>
    have ht := errTerm u v (h+1) (by omega)
    simp only [E,psum] at ih ⊢
    have hh (z : Int) : 2*(z+1)*(z+1+1)-(z+1) = (2*z*(z+1)-z)+(4*(z+1)-1) := by
      simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.mul_assoc]; omega
    simp only [Int.natCast_succ] at ht ⊢
    rw [hh]; omega

theorem strictE (u v h : Nat) (hh : h≥1) :
    0≤E u v h ∧ E u v h<2*(h:Int)*((h:Int)+1) := by
  have ha := energyBounds u v h
  omega

def anchor (h : Nat) : Int := (h:Int)*((h:Int)+1)+1
def T (h : Nat) := S0 (anchor h) h-2*(anchor h)*((h:Int)+1)+1

theorem gate (u v h : Nat) (hu : 1≤u) (hv : 1≤v) (hu' : u≤h) (hv' : v≤h) :
    Q (anchor h) u v h < T h ↔ u+v ≤ h+1 := by
  have hb := strictE u v h (by omega)
  have ha : 0 < anchor h := by
    have hpos := Int.mul_nonneg (show 0≤(h:Int) by omega) (show 0≤(h:Int)+1 by omega)
    unfold anchor; omega
  have he : E u v h < 2*anchor h := by
    unfold anchor; rw [Int.mul_add,←Int.mul_assoc]; omega
  rw [energyIdentity _ _ _ _ hu hv hu' hv']; unfold T
  constructor
  · intro hgate
    by_cases hl : u+v ≤ h+1
    · exact hl
    · have hd : 2*((h:Int)+1)-(u:Int)-(v:Int) ≤ (h:Int)+1-1 := by omega
      have hm := Int.mul_le_mul_of_nonneg_left hd (show 0≤2*anchor h by omega)
      rw [Int.mul_sub (2*anchor h) ((h:Int)+1) 1,Int.mul_one] at hm
      omega
  · intro hgate
    have hd : (h:Int)+1 ≤ 2*((h:Int)+1)-(u:Int)-(v:Int) := by omega
    have hm := Int.mul_le_mul_of_nonneg_left hd (show 0≤2*anchor h by omega)
    omega

theorem swap_N (u v i : Nat) : N u v i = N v u i := by simp [N, Int.add_comm]
theorem pivot_same (h j i : Nat) (hne : j≠i) :
    N i (h+1-i) j = N (i+1) (h+1-i) j := by
  simp only [N,hit]; by_cases hl : i ≤ j
  · simp [hl,show i+1≤j by omega]
  · simp [hl,show ¬i+1≤j by omega]
theorem pivot_gate (h i : Nat) (hi : 1≤i) (hi' : i<h) :
    Q (anchor h) i (h+1-i) h < T h ∧ ¬Q (anchor h) (i+1) (h+1-i) h < T h := by
  rw [gate _ _ _ hi (by omega) (by omega) (by omega),gate _ _ _ (by omega) (by omega) (by omega) (by omega)]
  omega
#print axioms energyIdentity
#print axioms strictE
#print axioms gate
#print axioms pivot_gate
end Defects

namespace DT
inductive Tree : Nat → Type
| ans {k : Nat} : Bool → Tree k
| ask {k : Nat} : Nat → Tree k → Tree k → Tree k → Tree (k+1)

def run {k} (t : Tree k) (u v : Nat) : Bool :=
  match t with
  | .ans b => b
  | .ask i z o t => if i<u then run z u v else if i<v then run o u v else run t u v

def up {k} (t : Tree k) : Tree (k+1) := .ask 0 t t t
theorem up_ok {k} (t : Tree k) (u v : Nat) : run (up t) u v = run t u v := by simp [up, run]

/-- If the larger defect v is in an interval of length 2^s strictly right of the
    smaller defect u, binary search locates v, with one query left to compare u. -/
def sep : (s start c : Nat) → Tree (s+1)
| 0, start, c => .ask (c-(start+1)) (.ans false) (.ans true) (.ans true)
| s+1, start, c =>
  let i := start+2^s
  .ask i (sep s i c) (sep s i c) (sep s start c)

theorem sep_ok (s start c u v : Nat) (hu : u≤start) (hv : start<v)
    (hb : v≤start+2^s) (hc : v≤c) : run (sep s start c) u v = decide (u+v≤c) := by
  induction s generalizing start with
  | zero =>
    simp only [Nat.pow_zero] at hb
    simp only [sep,run,ite_self]
    by_cases h : c-(start+1)<u
    · simp [h,show ¬u+v≤c by omega]
    · simp [h,show u+v≤c by omega]
  | succ s ih =>
    have hp := Nat.two_pow_pos s
    rw [Nat.pow_succ] at hb
    simp only [sep,run,if_neg (show ¬ start+2^s<u by omega)]
    split
    · rename_i h
      exact ih (start+2^s) (by omega) h (by omega)
    · rename_i h
      exact ih start hu hv (by omega)

/-- Generalized upper theorem does not need u≥lo. Points below lo always pass. -/
theorem upper (k lo hi : Nat) (hsize : hi<lo+2^k) :
    ∃ t : Tree k, ∀ u v, u≤v → v≤hi → run t u v = decide (u+v≤lo+hi) := by
  induction k using Nat.strongRecOn generalizing lo hi with
  | ind k ih =>
    match k with
    | 0 =>
      simp only [Nat.pow_zero] at hsize
      exact ⟨.ans true, fun u v huv hv => by simp [run,show u+v≤lo+hi by omega]⟩
    | 1 =>
      have hb : hi≤lo+1 := by omega
      refine ⟨.ask lo (.ans false) (.ans true) (.ans true),?_⟩
      intro u v huv hv
      simp only [run,ite_self]; split
      · simp [show ¬u+v≤lo+hi by omega]
      · simp [show u+v≤lo+hi by omega]
    | k+2 =>
      have hp := Nat.two_pow_pos k
      have h2 : 2^(k+1)=2^k*2 := Nat.pow_succ _ _
      have h4 : 2^(k+2)=2^(k+1)*2 := Nat.pow_succ _ _
      by_cases hh : hi < lo+2^(k+1)
      · obtain ⟨t,ht⟩ := ih (k+1) (by omega) lo hi hh
        exact ⟨up t,fun u v huv hv => (up_ok t u v).trans (ht u v huv hv)⟩
      · let j := hi-2^k
        have hj : j+2^k=hi := by dsimp [j]; omega
        have hsmall : j < (lo+2^k)+2^(k+1) := by omega
        obtain ⟨left,hl⟩ := ih (k+1) (by omega) (lo+2^k) j hsmall
        refine ⟨.ask j (.ans false) (sep k j (lo+hi)) left,?_⟩
        intro u v huv hv
        simp only [run]
        split
        · simp [show ¬u+v≤lo+hi by omega]
        · split
          · exact sep_ok _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
          · have ha := hl u v huv (by omega)
            have he : lo+2^k+j=lo+hi := by omega
            rw [he] at ha
            exact ha

theorem publicUpper (h k : Nat) (hk : h≤2^k) :
  ∃ t : Tree k, ∀ u v, 1≤u → u≤v → v≤h → run t u v = decide (u+v≤h+1) := by
  obtain ⟨t,ht⟩ := upper k 1 h (by omega)
  exact ⟨t,fun u v _ huv hv => by simpa [Nat.add_comm 1 h] using ht u v huv hv⟩

/-- Alternating staircase of H inputs (even indices pass, odd indices fail). -/
def uAt (s : Nat) := (s+1)/2+1
def vAt (h s : Nat) := h-s/2

theorem staircase (h s : Nat) (hs : s<h) :
    1≤uAt s ∧ uAt s≤vAt h s ∧ vAt h s≤h ∧
    (uAt s+vAt h s≤h+1 ↔ s%2=0) := by
  unfold uAt vAt; omega

/-- On the staircase every physical ternary query is only one binary cut. -/
theorem cut {k} (h i : Nat) (z o t : Tree k) :
    ∃ (p : Nat) (l r : Tree k), (l=z ∨ l=o ∨ l=t) ∧ (r=z ∨ r=o ∨ r=t) ∧
      ∀ s, s<h →
        run (.ask i z o t) (uAt s) (vAt h s) =
          (if s<p then run l (uAt s) (vAt h s) else run r (uAt s) (vAt h s)) := by
  by_cases hi : i≤h/2
  · refine ⟨2*i-1,o,z,Or.inr (Or.inl rfl),Or.inl rfl,?_⟩
    intro s hs
    simp only [run,uAt,vAt,if_pos (show i<h-s/2 by omega)]
    by_cases ha : s<2*i-1
    · simp [ha,show ¬i < (s+1)/2+1 by omega]
    · simp [ha,show i < (s+1)/2+1 by omega]
  · refine ⟨2*(h-i),o,t,Or.inr (Or.inl rfl),Or.inr (Or.inr rfl),?_⟩
    intro s hs
    simp only [run,uAt,vAt,if_neg (show ¬i < (s+1)/2+1 by omega)]
    have he : i<h-s/2 ↔ s<2*(h-i) := by omega
    simp [he]

theorem intervalBound {k} (t : Tree k) (h A B : Nat) (hab : A≤B) (hb : B≤h)
    (solves : ∀ s, A≤s → s<B → run t (uAt s) (vAt h s) = decide (s%2=0)) :
    B-A ≤ 2^k := by
  induction t generalizing A B with
  | @ans k b =>
    have hk := Nat.two_pow_pos k
    by_cases hx : A+1<B
    · have ha := solves A (by omega) (by omega)
      have hc := solves (A+1) (by omega) hx
      simp only [run] at ha hc
      by_cases hp : A%2=0
      · simp [hp] at ha
        simp [show ¬(A+1)%2=0 by omega,ha] at hc
      · simp [hp] at ha
        simp [show (A+1)%2=0 by omega,ha] at hc
    · omega
  | @ask k i z o t iz io it =>
    obtain ⟨p,l,r,hl,hr,hcut⟩ := cut h i z o t
    let m := max A (min B p)
    have hm1 : A≤m := by dsimp [m]; omega
    have hm2 : m≤B := by dsimp [m]; omega
    have hleft : ∀ s, A≤s → s<m → run l (uAt s) (vAt h s) = decide (s%2=0) := by
      intro s ha hs
      have hc:=hcut s (by omega)
      rw [if_pos (show s<p by dsimp [m] at hs; omega)] at hc
      exact hc.symm.trans (solves s ha (by omega))
    have hright : ∀ s, m≤s → s<B → run r (uAt s) (vAt h s) = decide (s%2=0) := by
      intro s ha hs
      have hc:=hcut s (by omega)
      rw [if_neg (show ¬s<p by dsimp [m] at ha; omega)] at hc
      exact hc.symm.trans (solves s (by omega) hs)
    have bl : m-A≤2^k := by
      rcases hl with hh|hh|hh <;> subst l
      · exact iz A m hm1 (by omega) hleft
      · exact io A m hm1 (by omega) hleft
      · exact it A m hm1 (by omega) hleft
    have br : B-m≤2^k := by
      rcases hr with hh|hh|hh <;> subst r
      · exact iz m B hm2 hb hright
      · exact io m B hm2 hb hright
      · exact it m B hm2 hb hright
    rw [Nat.pow_succ]; omega

theorem publicExact (h k : Nat) :
  (∃ t : Tree k, ∀ u v, 1≤u → u≤v → v≤h → run t u v = decide (u+v≤h+1)) ↔ h≤2^k := by
  constructor
  · rintro ⟨t,ht⟩
    have hb := intervalBound t h 0 h (by omega) (by omega) (by
      intro s _ hs
      obtain ⟨ha,hb,hc,hd⟩ := staircase h s hs
      simp only [ht _ _ ha hb hc,hd])
    simpa using hb
  · exact publicUpper h k
#print axioms publicExact
#print axioms publicUpper
end DT

namespace Defects
theorem N_bounds (u v i : Nat) : 0≤N u v i ∧ N u v i≤2 := by
  unfold N hit; split <;> split <;> decide
theorem N_mono (u v i j : Nat) (hj : i≤j) : N u v i≤N u v j := by
  unfold N hit; repeat' split <;> omega

def legal (h : Nat) (x : Nat→Int) : Prop :=
  x 0=anchor h ∧ x h=anchor h+(h:Int)-2 ∧
  (∀ i, i≤h → 0≤x i) ∧
  ∀ i, i<h → -1≤x (i+1)-x i ∧ x (i+1)-x i≤1

theorem pair_legal (h u v : Nat) (hu : 1≤u) (hv : 1≤v) (hu' : u≤h) (hv' : v≤h) :
  legal h (d (anchor h) u v) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [d,N,hit,show ¬u≤0 by omega, show ¬v≤0 by omega]
  · simp [d,N,hit,hu',hv']
  · intro i _
    have hb := N_bounds u v i
    have ha : 1 ≤ (h:Int)*((h:Int)+1) := by
      have ht := Int.mul_le_mul_of_nonneg_left (show 1≤(h:Int)+1 by omega) (show 0≤(h:Int) by omega)
      rw [Int.mul_one] at ht; omega
    unfold d anchor; omega
  · intro i _
    have hb := N_bounds u v i
    have hc := N_bounds u v (i+1)
    have hm := N_mono u v i (i+1) (by omega)
    unfold d; simp only [Int.natCast_succ]; omega

theorem extendMono {h : Nat} (f : Nat→Int) (step : ∀ i, i<h → f i≤f (i+1)) :
    ∀ i j, i≤j → j≤h → f i≤f j := by
  intro i j; induction j with
  | zero =>
    intro hij _
    have he : i=0 := by omega
    rw [he]
    omega
  | succ j ih =>
    intro hij hj
    by_cases hi : i≤j
    · exact Int.le_trans (ih hi (by omega)) (step j (by omega))
    · have he : i=j+1 := by omega
      subst i; omega

theorem firstHit (P : Nat→Prop) (h : Nat) (hp : P h) :
    ∃ t, t≤h ∧ P t ∧ ∀ i, i<t → ¬P i := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    by_cases hx : ∃ i, i<h ∧ P i
    · obtain ⟨i,hi,hp'⟩ := hx
      obtain ⟨t,ht,hpt,hn⟩ := ih i hi hp'
      exact ⟨t,by omega,hpt,hn⟩
    · exact ⟨h,by omega,hp,fun i hi good=>hx ⟨i,hi,good⟩⟩

theorem path_to_pair (h : Nat) (x : Nat→Int) (hx : legal h x) :
    ∃ u v, 1≤u ∧ u≤v ∧ v≤h ∧ ∀ i, i≤h → x i=d (anchor h) u v i := by
  obtain ⟨h0,hend,_,step⟩ := hx
  let f := fun i : Nat => anchor h+(i:Int)-x i
  have hz : f 0=0 := by simp [f,h0]
  have hf : f h=2 := by dsimp [f]; omega
  have hm := extendMono (h:=h) f (by
    intro i hi
    have hh:=step i hi
    dsimp [f]; simp only [Int.natCast_succ]; omega)
  obtain ⟨u,hu,hotu,minu⟩ := firstHit (fun i=>1≤f i) h (by omega)
  obtain ⟨v,hv,hotv,minv⟩ := firstHit (fun i=>2≤f i) h (by omega)
  change 1≤f u at hotu
  change 2≤f v at hotv
  have huv : u≤v := by
    by_cases hc : u≤v
    · exact hc
    · exact False.elim (minu v (by omega) (by omega))
  have hpos : 1≤u := by
    by_cases hc : u=0
    · subst u; omega
    · omega
  refine ⟨u,v,hpos,huv,hv,?_⟩
  intro i hi
  have hlo := hm 0 i (by omega) hi
  have hhi := hm i h hi (by omega)
  have hr : f i=N u v i := by
    unfold N hit
    by_cases a : u≤i
    · have h1:=hm u i a hi
      by_cases b : v≤i
      · have h2:=hm v i b hi
        simp [a,b]; omega
      · have h2:=minv i (by omega)
        change ¬2≤f i at h2
        simp [a,b]; omega
    · have h1:=minu i (by omega)
      change ¬1≤f i at h1
      simp [a,show ¬v≤i by omega]; omega
  dsimp [f] at hr
  unfold d; omega

theorem recover1 (u v i : Nat) (hu : u≤v) : 1≤N u v i ↔ u≤i := by
  unfold N hit; repeat' split <;> omega
theorem recover2 (u v i : Nat) (hu : u≤v) : 2≤N u v i ↔ v≤i := by
  unfold N hit; repeat' split <;> omega
theorem pair_unique (h u v p q : Nat) (ho : u≤v) (ho' : p≤q) (hv : v≤h) (hq : q≤h)
    (same : ∀ i, i≤h → d (anchor h) u v i=d (anchor h) p q i) : u=p ∧ v=q := by
  have hn (i : Nat) (hi : i≤h) : N u v i=N p q i := by
    have he := same i hi; unfold d at he; omega
  have h1 (i : Nat) (hi : i≤h) : u≤i ↔ p≤i := by
    rw [←recover1 u v i ho,←recover1 p q i ho',hn i hi]
  have h2 (i : Nat) (hi : i≤h) : v≤i ↔ q≤i := by
    rw [←recover2 u v i ho,←recover2 p q i ho',hn i hi]
  have := h1 u (by omega); have := h1 p (by omega)
  have := h2 v (by omega); have := h2 q (by omega); omega

def fixedSolves (h : Nat) (P : Nat→Prop) : Prop :=
  ∀ (u v p q : Nat), 1≤u → 1≤v → u≤h → v≤h → 1≤p → 1≤q → p≤h → q≤h →
    (∀ i, P i → d (anchor h) u v i = d (anchor h) p q i) →
    (Q (anchor h) u v h<T h ↔ Q (anchor h) p q h<T h)

theorem psum_congr (f g : Nat→Int) (h : Nat)
  (he : ∀ i, 1≤i → i≤h → f i=g i) : psum f h=psum g h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [psum,ih (fun i a b=>he i a (by omega)),he (h+1) (by omega) (by omega)]

theorem fixed_exact (h : Nat) (P : Nat→Prop) :
    fixedSolves h P ↔ ∀ i, 1≤i → i<h → P i := by
  constructor
  · intro hs i hi hi'
    by_cases hpi : P i
    · exact hpi
    · have hc := hs i (h+1-i) (i+1) (h+1-i) hi (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by
        intro j hj
        have hh := pivot_same h j i (by intro he; subst j; contradiction)
        unfold d; rw [hh])
      have hw := pivot_gate h i hi hi'
      exact False.elim (hw.2 (hc.1 hw.1))
  · intro hs u v p q hu hv hu' hv' hp hq hp' hq' same
    have he (i : Nat) (a : 1≤i) (b : i≤h) : d (anchor h) u v i=d (anchor h) p q i := by
      by_cases hh : i=h
      · subst i; simp [d,N,hit,hu',hv',hp',hq']
      · exact same i (hs i a (by omega))
    have heq : Q (anchor h) u v h=Q (anchor h) p q h := by
      unfold Q
      rw [psum_congr _ (fun i=>sq (d (anchor h) p q i)) h (fun i a b=>congrArg sq (he i a b))]
    rw [heq]

#print axioms path_to_pair
#print axioms pair_unique
#print axioms fixed_exact
end Defects
```

### audit.py
```python
from functools import cache
from itertools import combinations
from math import isqrt
from collections import Counter

def m8(nmax=4):
    for n in range(1,nmax+1):
        adj=[]; edges=[]
        for leaves in range(1,n+1):
            t=len(adj)
            adj.extend([sum(1<<i for i in range(t+1,t+leaves+1))]+[1<<t]*leaves)
            edges.extend((t,i) for i in range(t+1,t+leaves+1))
        V=len(adj)
        @cache
        def vertices(A):
            return tuple(i for i in range(V) if A>>i&1)
        @cache
        def active(A):
            return sum(1<<i for i in vertices(A) if adj[i]&A)
        @cache
        def game(A,r):
            if not A:return 0
            if r==1:return A.bit_count()
            ans=game(A,r-1) # empty first batch allowed
            B=A
            while B:
                cost=B.bit_count()
                if cost<ans:
                    C=A^B
                    # all zero: same edge decision on C; singleton hit: OR of unqueried neighbors.
                    # >=2 first hits: answer already determined.
                    dirty=max(((adj[i]&C).bit_count() for i in vertices(B)), default=0)
                    if cost+dirty<ans:
                        ans=min(ans,cost+max(dirty,game(active(C),r-1)))
                B=(B-1)&A
            return ans
        @cache
        def center(t,r):
            if r==1:return t*(t+3)//2
            if t==0:return 0
            return min(t-s+max(t,center(s,r-1)) for s in range(t+1))
        values=[]
        for r in range(1,n+1):
            full=game((1<<V)-1,r)
            cf=next(e for e in range(V+1) if n<=(r-1)*(e+1)+(isqrt(8*e+9)-1)//2)+n+1
            assert full==center(n,r)==cf
            values.append(full)
        print(f'M8 n={n} V={V} all-subset minimax {values} states={game.cache_info().currsize}')
    # Second, raw input/outcome DP, independent even of graph recurrence, through 9 vertices.
    for n in range(1,4):
        E=set();V=0
        for l in range(1,n+1):
            E.update((1<<V)|(1<<(V+i)) for i in range(1,l+1));V+=l+1
        universe=(0,)+tuple(1<<i for i in range(V))+tuple((1<<i)|(1<<j) for i,j in combinations(range(V),2))
        @cache
        def solve(S,A,r):
            positive=any(x in E for x in S);negative=any(x not in E for x in S)
            if not (positive and negative): return 0
            if not r:return 10**5
            best=A.bit_count()
            B=A
            while B:
                z=B.bit_count()
                if z<best:
                    cells={}
                    for x in S:cells.setdefault(x&B,[]).append(x)
                    v=0
                    for T in cells.values():
                        v=max(v,solve(tuple(T),A^B,r-1))
                        if z+v>=best:break
                    best=min(best,z+v)
                B=(B-1)&A
            return best
        for r in range(1,n+1):
            if n==3 and r==1:pass
            raw=solve(universe,(1<<V)-1,r)
            cf=next(e for e in range(V+1) if n<=(r-1)*(e+1)+(isqrt(8*e+9)-1)//2)+n+1
            assert raw==cf
        print('M8 raw profile DP n=',n,'states=',solve.cache_info().currsize)

def m9():
    total=0;pivots=0;states=0;maxres=None
    for H in range(1,33):
        a=H*(H+1)+1;b=a+H-2
        S0=sum((a+i)**2 for i in range(H+1));T=S0-2*a*(H+1)+1
        def data(u,v):
            ns=tuple(int(u<=i)+int(v<=i) for i in range(H+1))
            d=tuple(a+i-z for i,z in enumerate(ns))
            E=sum(z*(2*i-z) for i,z in enumerate(ns))
            Q=sum(x*x for x in d)
            assert d[-1]==b and min(d)>=0 and all(abs(x-y)<=1 for x,y in zip(d,d[1:]))
            assert Q==S0-2*a*(2*(H+1)-u-v)-E and 0<=E<2*H*(H+1)
            assert (Q<T)==(u+v<=H+1)
            return d,Q<T,E
        # Independently generate physical paths by walking, pruning only with distance-to-end.
        def paths(d,i):
            if i==H:
                if d==b:yield (d,)
                return
            for x in (d-1,d,d+1):
                if x>=0 and abs(b-x)<=H-i-1:
                    for p in paths(x,i+1):yield (d,)+p
        seen=set(paths(a,0));pairs={}
        for u in range(1,H+1):
            for v in range(u,H+1):
                d,lab,E=data(u,v);assert d in seen;seen.remove(d);pairs[u,v]=d;total+=1
        assert not seen
        for i in range(1,H):
            A=sorted((i,H+1-i));B=sorted((i+1,H+1-i))
            assert [j for j,(x,y) in enumerate(zip(pairs[tuple(A)],pairs[tuple(B)])) if x!=y]==[i]
            assert sum(A)<=H+1<sum(B);pivots+=1
        @cache
        def rect(a,b,c,d):
            if a+c>H+1 or b+d<=H+1:return 0
            # N_i=1 has already separated the two defects. All future queries split one axis.
            return 1+min([max(rect(a,i,c,d),rect(i+1,b,c,d)) for i in range(a,b)]+
                         [max(rect(a,b,c,i),rect(a,b,i+1,d)) for i in range(c,d)])
        @cache
        def tri(l,r):
            if 2*l>H+1 or 2*r<=H+1:return 0
            return 1+min(max(tri(l,i),rect(l,i,i+1,r),tri(i+1,r)) for i in range(l,r))
        val=tri(1,H);assert val==(H-1).bit_length()
        states+=rect.cache_info().currsize+tri.cache_info().currsize
        maxres=val
    print(f'M9 H=1..32: {total} paths, {pivots} fixed pivotal pairs, {states} exact minimax states, D(32)={maxres}')
if __name__=='__main__':
    m8();m9()
```

### LEAN_CHECK.txt
```text
Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)
lean --trust=0 -DwarningAsError=true M8StarBatchExact.lean
'Stars.capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Stars.exactRounds' depends on axioms: [propext, Classical.choice, Quot.sound]
lean --trust=0 -DwarningAsError=true M9UnitStepSeparation.lean
'Defects.energyIdentity' depends on axioms: [propext, Quot.sound]
'Defects.strictE' depends on axioms: [propext, Classical.choice, Quot.sound]
'Defects.gate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Defects.pivot_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
'DT.publicExact' depends on axioms: [propext, Classical.choice, Quot.sound]
'DT.publicUpper' depends on axioms: [propext, Quot.sound]
'Defects.path_to_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'Defects.pair_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'Defects.fixed_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### CHECKS.txt
```text
M8 n=1 V=2 all-subset minimax [2] states=1
M8 n=2 V=5 all-subset minimax [5, 3] states=9
M8 n=3 V=9 all-subset minimax [9, 5, 4] states=106
M8 n=4 V=14 all-subset minimax [14, 7, 6, 5] states=2409
M8 raw profile DP n= 1 states= 5
M8 raw profile DP n= 2 states= 142
M8 raw profile DP n= 3 states= 4461
M9 H=1..32: 5984 paths, 496 fixed pivotal pairs, 328016 exact minimax states, D(32)=5
```
