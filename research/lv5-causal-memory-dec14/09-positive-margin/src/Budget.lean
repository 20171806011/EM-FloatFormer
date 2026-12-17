import Geometry

/-! Exact route-dependent regret and shared-capacity rigidity. Relies on
Coupled.atom_eq for the conditional Bernoulli observation. -/
noncomputable section
namespace Margin
namespace Budget

open Twin
abbrev G := Bool → ℝ

def bound (p : G) := ∀ z, |p z| ≤ 1/32
def g (p : G) (z : Bool) := (1:ℝ)/4 + max (p z) 0
def dial (p : G) (a : Cmd) := 32*p a.1
def beta (p : G) (a : Cmd) (z : Bool) := branch (dial p a) a z
def gap (p : G) (a : Cmd) (z : Bool) := 3/4*g p z-beta p a z
def ref (p : G) (q : Bool) := if q then 1/2-(3/8)*(g p false+g p true) else 1/4
def loss (p : G) (R : Row) (q : Bool) :=
  sum₂ fun z => sum₂ fun y => atom (dial p (R.cmd z)) (R.cmd z) z y q (R.out z y q)
def extra (p : G) (R : Row) (q : Bool) := loss p R q-ref p q
def term (p : G) (R : Row) (q z y : Bool) :=
  if q then 1/4*(gap p (R.cmd z) z + if R.out z y true=y then 0 else 2*beta p (R.cmd z) z)
  else if R.out z y false=z then 0 else 1/8
def fee (x : ℝ) (b : Bool) := max x 0 - if b then x else 0

theorem expectation (p : G) (R : Row) (q : Bool) :
    extra p R q = sum₂ fun z => sum₂ fun y => term p R q z y := by
  simp only [extra,loss,sum₂,atom_eq]
  cases q
  · simp only [Bool.false_eq_true,ite_false,err,term,gap,ref,beta]
    split_ifs <;> norm_num
  simp only [ite_true,err,term,gap,ref,beta]
  ring

theorem gain_bounds (p : G) (hp : bound p) (a : Cmd) :
    7/32 ≤ gain (dial p a) a.2 ∧ gain (dial p a) a.2 ≤ 9/32 := by
  have h := abs_le.mp (hp a.1)
  obtain ⟨r,b⟩ := a
  cases b
  · norm_num [gain,dial]
  change 7/32 ≤ (1:ℝ)/4 + 32*p r/32 ∧ (1:ℝ)/4 + 32*p r/32 ≤ 9/32
  constructor <;> linarith only [h.1,h.2]

theorem beta_nonneg (p : G) (hp : bound p) (a : Cmd) (z : Bool) :
    0 ≤ beta p a z := by
  have hg := (gain_bounds p hp a).1
  simp only [beta,branch,hit]
  split <;> linarith only [hg]

theorem right_gap (p : G) (a : Cmd) (z : Bool) (h : a.1=z) :
    gap p a z = 3/4*fee (p z) a.2 := by
  simp only [gap,beta,branch,dial,h,hit,gain,g,fee,ite_true]
  cases a.2 <;> simp <;> ring

theorem wrong_gap (p : G) (hp : bound p) (a : Cmd) (z : Bool) (h : a.1≠z) :
    15/128 ≤ gap p a z := by
  have hh := (gain_bounds p hp a).2
  simp only [gap,beta,branch,hit,ite_eq_right h.symm,g]
  linarith only [hh,le_max_right (p z) 0]

theorem fee_nonneg (x : ℝ) (b : Bool) : 0 ≤ fee x b := by
  cases b <;> simp only [fee,Bool.false_eq_true,ite_false,ite_true] <;>
    linarith only [le_max_left x 0,le_max_right x 0]

theorem gap_nonneg (p : G) (hp : bound p) (a : Cmd) (z : Bool) :
    0 ≤ gap p a z := by
  by_cases h : a.1=z
  · rw [right_gap p a z h]
    have hh := fee_nonneg (p z) a.2
    linarith only [hh]
  have hh := wrong_gap p hp a z h
  linarith only [hh]

theorem misses_lower (p : G) (hp : bound p) (R : Row) (z y : Bool) :
    gap p (R.cmd z) z / 4 ≤ term p R true z y := by
  simp only [term,ite_true]
  split <;> linarith only [beta_nonneg p hp (R.cmd z) z]

theorem branch_floor (p : G) (hp : bound p) (R : Row) (z : Bool) :
    gap p (R.cmd z) z / 2 ≤ extra p R true := by
  rw [expectation]
  unfold sum₂
  cases z <;> linarith only [misses_lower p hp R false false,misses_lower p hp R false true,
    misses_lower p hp R true false,misses_lower p hp R true true,
    gap_nonneg p hp (R.cmd false) false,gap_nonneg p hp (R.cmd true) true]

theorem route_forced (p : G) (hp : bound p) (R : Row) {e : ℝ}
    (he : e < 15/256) (hs : extra p R true ≤ e) (z : Bool) :
    (R.cmd z).1=z := by
  by_contra h
  linarith only [he,hs,wrong_gap p hp _ z h,branch_floor p hp R z]

theorem cost_floor (p : G) (hp : bound p) (R : Row) (hr : ∀ z, (R.cmd z).1=z) :
    3/8*(fee (p false) (R.cmd false).2 + fee (p true) (R.cmd true).2) ≤ extra p R true := by
  rw [expectation]
  unfold sum₂
  linarith only [misses_lower p hp R false false,misses_lower p hp R false true,
    misses_lower p hp R true false,misses_lower p hp R true true,
    right_gap p (R.cmd false) false (hr false),right_gap p (R.cmd true) true (hr true)]

theorem cost_exact (p : G) (R : Row) (hc : correct R) :
    extra p R false = 0 ∧
      extra p R true = 3/8*(fee (p false) (R.cmd false).2 + fee (p true) (R.cmd true).2) := by
  constructor <;> rw [expectation] <;> unfold sum₂
  · simp [term,hc.2,bit]
  simp [term,hc.2,bit,right_gap p _ _ (hc.1 _)]
  ring

theorem mode_forced (p : G) (hp : bound p) (R : Row) {e : ℝ}
    (he : e < 15/256) (hs : extra p R true ≤ e) (z : Bool) (b : Bool)
    (hh : e < 3/8*(if b then p z else -p z)) : R.cmd z = (z,b) := by
  have hr := route_forced p hp R he hs z
  apply Prod.ext hr
  change (R.cmd z).2=b
  have hc := (branch_floor p hp R z).trans hs
  rw [right_gap p _ z hr] at hc
  cases b <;> cases h : (R.cmd z).2 <;> simp only [fee,h,ite_true,Bool.false_eq_true,ite_false] at hh hc ⊢ <;>
    linarith only [hc,hh,le_max_left (p z) 0,le_max_right (p z) 0]

theorem three_slots [Fintype K] (act : K → Cmd)
    (hK : Fintype.card K ≤ 3)
    (h00 : (false,false) ∈ Set.range act) (h01 : (false,true) ∈ Set.range act)
    (h10 : (true,false) ∈ Set.range act) :
    (true,true) ∉ Set.range act := by
  intro h11
  have hs : Function.Surjective act := by
    intro z
    obtain ⟨a,b⟩ := z
    cases a <;> cases b <;> assumption
  have h := Fintype.card_le_of_surjective act hs
  simp [Cmd] at h
  omega

theorem forced_dictionary [Fintype K] (act : K → Cmd)
    (hK : Fintype.card K ≤ 3)
    (rA rB : Bool → K) (outA outB : Bool → Bool → Bool → Bool) {e : ℝ}
    (he : e < 3/256)
    (hA : extra (fun _ => -1/32) ⟨fun z => act (rA z),outA⟩ true ≤ e)
    (hB : extra (fun z => if z then -1/32 else 1/32) ⟨fun z => act (rB z),outB⟩ true ≤ e) :
    (true,true) ∉ Set.range act := by
  have hlo : e < 15/256 := by linarith only [he]
  have hba : bound (fun _ => -1/32) := by intro z; norm_num
  have hbb : bound (fun z => if z then -1/32 else 1/32) := by intro z; cases z <;> norm_num
  apply three_slots act hK
  · exact ⟨rA false,mode_forced _ hba _ hlo hA false false (by norm_num; exact he)⟩
  · exact ⟨rB false,mode_forced _ hbb _ hlo hB false true (by norm_num; exact he)⟩
  · exact ⟨rA true,mode_forced _ hba _ hlo hA true false (by norm_num; exact he)⟩

theorem work_price {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1/256) (b : Bool) (R : Row)
    (hc : correct R) (hr : (R.cmd true).2=false) :
    extra (fun z => if z then (1:ℝ)/128-a/2 else (if b then a else -a)) R true =
      if (R.cmd false).2=b then 3/1024-3*a/16 else 3/1024+3*a/16 := by
  have hh : 0 ≤ (1:ℝ)/128-a/2 := by linarith only [hb]
  rw [(cost_exact _ R hc).2,hr]
  cases b <;> cases h : (R.cmd false).2 <;>
    norm_num [fee,max_eq_left ha,max_eq_right (neg_nonpos.mpr ha),max_eq_left hh] <;> ring

theorem wrong_work_floor {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1/256) (b : Bool) (R : Row)
    (hr : ∀ z, (R.cmd z).1=z) (hr1 : (R.cmd true).2=false) (hw : (R.cmd false).2≠b) :
    3/1024+3*a/16 ≤ extra (fun z => if z then (1:ℝ)/128-a/2 else (if b then a else -a)) R true := by
  let p : G := fun z => if z then (1:ℝ)/128-a/2 else (if b then a else -a)
  have hh : 0 ≤ (1:ℝ)/128-a/2 := by linarith only [hb]
  have hp : bound p := by
    intro z
    cases z
    · cases b <;> simp [p,abs_of_nonneg ha] <;> linarith only [hb]
    change |(1:ℝ)/128-a/2| ≤ 1/32
    rw [abs_of_nonneg hh]
    linarith only [ha]
  have hc := cost_floor p hp R hr
  rw [hr1] at hc
  cases b <;> cases h : (R.cmd false).2 <;> simp [h] at hw
  all_goals
    norm_num [p,fee,h,max_eq_left ha,max_eq_right (neg_nonpos.mpr ha),max_eq_left hh] at hc ⊢
    linarith only [hc]
end Budget
end Margin
