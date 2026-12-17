import TwoLeastSquares

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section UniformDual

variable {A : OrderedLoud} {V U : ℕ → ℝ} {k i j m l : ℕ} {C u t : ℝ}

variable {w : Slot k → ℝ}

def lsStart (k : ℕ) := 1/(2*((k:ℝ)+4)^3)

def lsUniform (k : ℕ) (_ : Slot k) := 1/(((k:ℝ)+1)*2)

theorem ls_start_pos (k : ℕ) : 0<lsStart k := by unfold lsStart;positivity

theorem start_distribution (k : ℕ) : distribution (lsUniform k) := by
  constructor
  · intro i
    unfold lsUniform
    positivity
  unfold lsUniform
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool]
  push_cast
  field_simp

theorem start_minorant (k : ℕ) : minorant (lsUniform k) (lsStart k) := by
  have hw := start_distribution k
  refine ⟨hw,fun V => ?_⟩
  obtain ⟨r,hr⟩ := slot_max V k
  have hv : lsUniform k r*quadRow V r≤lsFee (lsUniform k) V := by
    exact Finset.single_le_sum (f:=fun t => lsUniform k t*quadRow V t)
      (fun j _ => mul_nonneg (hw.1 j) (by unfold quadRow freePane;positivity))
      (Finset.mem_univ _)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hr (hw.1 r)).trans hv)
  have he := guard_lower k
  have hf := mul_le_mul_of_nonneg_left he
    (show 0≤(k:ℝ)+4 by positivity)
  unfold lsStart lsUniform
  field_simp
  linarith only [hf]

def lsSolves (w : Slot k → ℝ) (V : ℕ → ℝ) :=
  ∀ U,lsFee w V≤lsFee w U

theorem solves_difference (hw : distribution w) (h : lsSolves w V) (U : ℕ → ℝ) :
    lsFee w U=lsFee w V+lsShift w V U := by
  apply line_stationary (shift_sign hw _ _)
  intro u
  exact (h _).trans_eq (ls_identity V U w u)

theorem solves_unique (hw : minorant w C) (hc : 0<C)
    (hV : lsSolves w V) (hU : lsSolves w U) (m : ℕ) (hm : m<k+4) :
    V m=U m := by
  have hs := solves_difference hw.1 hV U
  have he : lsShift w V U=0 := by
    exact le_antisymm (by linarith only [hU V,hs]) (shift_sign hw.1 _ _)
  have ht := ls_point hw hc V U m hm
  rw [he,zero_div,Real.sqrt_zero,mul_zero] at ht
  exact sub_eq_zero.mp (abs_nonpos_iff.mp ht)

end UniformDual

section DualStep

variable {A : OrderedLoud} {V U : ℕ → ℝ} {k i j m l : ℕ} {C u t : ℝ}

variable {w : Slot k → ℝ}

variable {δ α q : ℝ}

theorem square_transfer (x y : ℝ) (hq : 0≤q) :
    q*((1-q)*x^2)≤q*y^2+(x-y)^2 := by
  linarith only [sq_nonneg (y-(1-q)*x),mul_nonneg hq (sq_nonneg (x-y))]

theorem fee_transfer (V U : ℕ → ℝ) (r : Slot k) (hq : 0≤q) :
    q*((1-q)*quadRow V r)≤q*quadRow U r+quadShift V U k r.1.val (lip r) := by
  unfold quadRow freePane quadShift
  simp only [←mul_div_assoc,Finset.mul_sum,←add_div,←Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine Finset.sum_le_sum fun l _ => ?_
  linarith only [square_transfer (V l-freeEdge V k (lip r))
    (U l-freeEdge U k (lip r)) hq]

def forwardStep (k : ℕ) (δ : ℝ) := δ/(4096*((k:ℝ)+4)^5)

theorem forward_width (k : ℕ) (hd : 0<δ) (he : δ≤1) :
    0<forwardStep k δ ∧ forwardStep k δ≤1/2 := by
  have hv : (1:ℝ)≤((k:ℝ)+4)^5 := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) k])
  unfold forwardStep
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith only [hv,he])⟩

theorem solver_cap (hw : minorant w (lsStart k)) (hd : 0<δ) (V U : ℕ → ℝ) (r : Slot k) :
    2*forwardStep k δ*quadShift V U k r.1.val (lip r) ≤ δ/4*lsShift w V U := by
  have hh := ls_single_cap hw (ls_start_pos k) V U r
  unfold lsStart at hh
  field_simp at hh
  unfold forwardStep
  field_simp
  linarith only [hh]

theorem growth_test {d x y z Q : ℝ} (hd : 0<δ) (he : δ≤1) (hu : d≤1/2)
    (ha : 0<α) (hb : α≤1/2) (hx : d+δ≤x)
    (hz : 0≤z) (hq : 2*α*Q≤δ/4*z)
    (hf : δ/4*((1-δ/4)*x)≤δ/4*y+Q) :
    d+α*δ/2 ≤ (1-α)*(d+z)+α*y := by
  have h₁ : d+δ/2 ≤ (1-δ/4)*x := by
    linarith only [mul_le_mul_of_nonneg_left hx (show 0≤1-δ/4 by linarith only [he]),
      mul_le_mul_of_nonneg_right hu hd.le,mul_le_mul_of_nonneg_right he hd.le,hd]
  have h₂ := (mul_le_mul_of_nonneg_left h₁
    (show 0≤δ/4 by positivity)).trans hf
  apply le_of_mul_le_mul_left _ hd
  linarith only [mul_le_mul_of_nonneg_left h₂ ha.le,hq,
    mul_le_mul_of_nonneg_right hb (mul_nonneg hd.le hz)]

end DualStep

section Promote

variable {A : OrderedLoud} {V U : ℕ → ℝ} {k i j m l : ℕ} {C u t : ℝ}

variable {w : Slot k → ℝ}

variable {δ α q : ℝ}

def promote (w : Slot k → ℝ) (δ : ℝ) (r : Slot k) (i : Slot k) :=
  (1-forwardStep k δ)*w i+forwardStep k δ*flag r i

theorem promote_distribution (hw : distribution w) (hd : 0<δ) (he : δ≤1)
    (r : Slot k) : distribution (promote w δ r) := by
  obtain ⟨ha,hb⟩ := forward_width k hd he
  have hh : 0≤1-forwardStep k δ := by linarith only [hb]
  constructor
  · intro i
    have hi := hw.1 i
    unfold promote flag
    split <;> positivity
  unfold promote
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hw.2]
  simp [flag]

theorem promote_fee (w : Slot k → ℝ) (δ : ℝ) (r : Slot k) (U : ℕ → ℝ) :
    lsFee (promote w δ r) U=
    (1-forwardStep k δ)*lsFee w U+forwardStep k δ*quadRow U r := by
  simp only [lsFee,promote,add_mul,Finset.sum_add_distrib,mul_assoc,
    ←Finset.mul_sum]
  simp [flag]

theorem minorant_low (h : minorant w C) (hc : u≤C) : minorant w u :=
  ⟨h.1,fun U => hc.trans (h.2 U)⟩

theorem promote_grows (h : minorant w C) (hc : lsStart k≤C)
    (hd : 0<δ) (he : δ≤1) (hs : lsSolves w V)
    {r : Slot k} (hv : lsFee w V+δ<quadRow V r) :
    minorant (promote w δ r) (C+forwardStep k δ*δ/2) := by
  obtain ⟨ha,hb⟩ := forward_width k hd he
  refine ⟨promote_distribution h.1 hd he r,fun U => ?_⟩
  rw [promote_fee,solves_difference h.1 hs U]
  refine (add_le_add_left (h.2 V) _).trans ?_
  exact growth_test hd he ((hs flatLoud.v).trans (flat_upper h.1)) ha hb hv.le
    (shift_sign h.1 V U) (solver_cap (minorant_low h hc) hd V U r)
    (fee_transfer V U r (by positivity))

inductive trial (k : ℕ) (δ : ℝ) : ℕ → (Slot k → ℝ) → Prop
  | start : trial k δ 0 (lsUniform k)
  | next {n : ℕ} {w : Slot k → ℝ} (prior : trial k δ n w)
      (V : ℕ → ℝ) (solves : lsSolves w V) (r : Slot k)
      (violated : lsFee w V+δ<quadRow V r) :
      trial k δ (n+1) (promote w δ r)

theorem trial_bound (hd : 0<δ) (he : δ≤1) {n : ℕ} (ht : trial k δ n w) :
    minorant w (lsStart k+n*(forwardStep k δ*δ/2)) := by
  have ha := (forward_width k hd he).1
  induction ht with
  | start =>
    simp only [Nat.cast_zero,zero_mul,add_zero]
    exact start_minorant _
  | @next n w _ V hs r hv ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
    exact promote_grows ih (le_add_of_nonneg_right (by positivity)) hd he hs hv

end Promote

section SlotSolver

variable {A : OrderedLoud} {V U : ℕ → ℝ} {k i j m l : ℕ} {C u t : ℝ}

variable {w : Slot k → ℝ}

variable {δ α q : ℝ}

def finished (w : Slot k → ℝ) (V : ℕ → ℝ) (δ : ℝ) :=
  lsSolves w V ∧ freePrice V k (lsFee w V+δ)

theorem trial_limit (hd : 0<δ) (he : δ≤1) {n : ℕ} (ht : trial k δ n w) :
    (n:ℝ)*(forwardStep k δ*δ)<1 := by
  have hs := dual_bound (trial_bound hd he ht)
  linarith only [hs,(loud_band k).2,ls_start_pos k]

theorem trial_extension (k n : ℕ) (hd : 0<δ) (he : δ≤1) :
    (∃ w,trial k δ n w) ∨
    ∃ m w V,m<n ∧ trial k δ m w ∧ finished w V δ := by
  induction n with
  | zero => exact Or.inl ⟨_,trial.start⟩
  | succ n ih =>
    rcases ih with ⟨w,hw⟩|⟨m,w,V,hm,hw,hv⟩
    · have hh := trial_bound hd he hw
      have ha := (forward_width k hd he).1
      have hb := ls_start_pos k
      obtain ⟨V,hV⟩ := ls_minimum hh (by positivity)
      by_cases ht : freePrice V k (lsFee w V+δ)
      · exact Or.inr ⟨n,w,V,by omega,hw,hV,ht⟩
      rw [slot_iff] at ht
      push Not at ht
      obtain ⟨r,hr⟩ := ht
      exact Or.inl ⟨_,trial.next hw V hV r hr⟩
    exact Or.inr ⟨m,w,V,by omega,hw,hv⟩

theorem accepted (hw : distribution w) (ht : finished w V δ) :
    lsFee w V≤leastLoud k ∧ leastLoud k≤lsFee w V+δ ∧
      ∃ A,pricedWindows A k (lsFee w V+δ) := by
  exact ⟨dual_bound (w:=w) ⟨hw,ht.1⟩,free_floor ht.2,reorder_price ht.2⟩

theorem slot_solver (k n : ℕ) (hd : 0<δ) (he : δ≤1)
    (hn : 1≤(n:ℝ)*(forwardStep k δ*δ)) :
    ∃ m w V,m<n ∧ trial k δ m w ∧ finished w V δ ∧
      lsFee w V≤leastLoud k ∧ leastLoud k≤lsFee w V+δ ∧
      ∃ A,pricedWindows A k (lsFee w V+δ) := by
  rcases trial_extension k n hd he with ⟨w,hw⟩|⟨m,w,V,hm,hw,hv⟩
  · exact False.elim ((not_le.mpr (trial_limit hd he hw)) hn)
  exact ⟨m,w,V,hm,hw,hv,accepted (trial_bound hd he hw).1 hv⟩

def lsBudget (k n : ℕ) := 4096*(k+4)^5*4^n

theorem dyadic_solver (k n : ℕ) :
    ∃ m w V,m<lsBudget k n ∧ trial k (pix n) m w ∧ finished w V (pix n) ∧
      lsFee w V≤leastLoud k ∧ leastLoud k≤lsFee w V+pix n ∧
      ∃ A,pricedWindows A k (lsFee w V+pix n) := by
  refine slot_solver k (lsBudget k n) (pix_pos n)
    ((pix_le (Nat.zero_le n)).trans (by norm_num [pix])) ?_
  unfold forwardStep lsBudget pix
  push_cast
  rw [show (4:ℝ)^n=(2^n)^2 by rw [←pow_mul,mul_comm n 2,pow_mul];norm_num]
  field_simp
  exact le_rfl

end SlotSolver

section DualToDevice

variable {A : OrderedLoud} {V U : ℕ → ℝ} {k i j m l : ℕ} {C u t : ℝ}

variable {w : Slot k → ℝ}

theorem issued_tables (hw : distribution w) (n : ℕ) (h : finished w V (pix (n+2)))
    (s : Bool) :
    lsFee w V≤leastLoud k ∧ leastLoud k≤lsFee w V+pix (n+2) ∧
    gridAffordable false s (sliceSize s k) (2*sliceSize s k) (k+4)
      (n+14) (lsFee w V+pix n) ∧
    gridAffordable true s (copies s ((k+1)*16*(n+6)+1)) (2*sliceSize s k) (k+4)
      (n+14) (lsFee w V+pix n) := by
  obtain ⟨hp,hq,A,hA⟩ := accepted hw h
  have ha : pix (n+2)=pix n/4 := by unfold pix;rw [pow_add];ring
  have hb : pix (n+6)=pix n/64 := by unfold pix;rw [pow_add];ring
  have hh : lsFee w V+pix n=lsFee w V+3*pix n/4+pix (n+2) := by rw [ha];ring
  refine ⟨hp,hq,?_,?_⟩
  · rw [hh]
    exact grid_affordable (lift_cost (slice_terminal hA s) le_rfl le_rfl le_rfl
      (by linarith only [ha,pix_pos n])) (n+2)
  rw [hh]
  exact grid_affordable (lift_cost (exact_to_stream hA s (n+6)) le_rfl le_rfl le_rfl
    (by linarith only [ha,hb,pix_pos n])) (n+2)

theorem dual_to_device (s : Bool) (k n : ℕ) :
    ∃ m w V,m<lsBudget k (n+2) ∧ trial k (pix (n+2)) m w ∧
      finished w V (pix (n+2)) ∧
      lsFee w V≤leastLoud k ∧ leastLoud k≤lsFee w V+pix (n+2) ∧
      gridAffordable false s (sliceSize s k) (2*sliceSize s k) (k+4)
        (n+14) (lsFee w V+pix n) ∧
      gridAffordable true s (copies s ((k+1)*16*(n+6)+1)) (2*sliceSize s k) (k+4)
        (n+14) (lsFee w V+pix n) := by
  obtain ⟨m,w,V,hm,hw,hV,_⟩ := dyadic_solver k (n+2)
  have hd := trial_bound (pix_pos _) ((pix_le (Nat.zero_le _)).trans
    (by norm_num [pix])) hw
  exact ⟨m,w,V,hm,hw,hV,issued_tables hd.1 n hV s⟩

end DualToDevice

section NormalForm

variable {A : OrderedLoud} {V U : ℕ → ℝ} {k i j m l : ℕ} {C u t : ℝ}

variable {w : Slot k → ℝ}

def linGate (X : ℕ → ℝ) (k j : ℕ) :=
  if j=0 then 0 else if j≤k then (X (j-1)+X (j-1+4))/2 else 0

def bump (m j : ℕ) : ℝ := if j=m then 1 else 0

def lsSlope (w : Slot k → ℝ) (V X : ℕ → ℝ) :=
  ∑ r : Slot k,∑ j∈winset r.1.val,
    (w r*(V j-freeEdge V k (lip r))/2)*(X j-linGate X k (lip r))

def balanced (w : Slot k → ℝ) (V : ℕ → ℝ) :=
  ∀ j,j<k+4 → lsSlope w V (bump j)=0

theorem gate_diff (V U : ℕ → ℝ) (k j : ℕ) :
    linGate (U-V) k j=freeEdge U k j-freeEdge V k j := by
  simp only [linGate,freeEdge,gateForm,Pi.sub_apply]
  split_ifs <;> ring

theorem ls_diagonal (w : Slot k → ℝ) (V U : ℕ → ℝ) :
    lsFee w U=lsFee w V+lsSlope w V (U-V)+lsShift w V U := by
  simp only [lsFee,lsSlope,lsShift,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [quadRow,freePane,quadShift,←mul_div_assoc,Finset.mul_sum,Finset.sum_div,
    ←Finset.sum_add_distrib,gate_diff,Pi.sub_apply]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem bump_value (X : ℕ → ℝ) (hl : l<k+4) :
    ∑ j∈Finset.range (k+4),X j*bump j l=X l := by
  simp [bump,hl]

theorem bump_gate (X : ℕ → ℝ) (k i : ℕ) :
    ∑ j∈Finset.range (k+4),X j*linGate (bump j) k i=linGate X k i := by
  by_cases hz : i=0
  · simp [linGate,hz]
  by_cases hi : i≤k
  · simp only [linGate,ite_eq_right hz,ite_eq_left hi,←mul_div_assoc,mul_add,
      ←Finset.sum_div,Finset.sum_add_distrib]
    rw [bump_value X (by omega),bump_value X (by omega)]
  simp [linGate,hz,hi]

theorem normals_expand (w : Slot k → ℝ) (V X : ℕ → ℝ) :
    ∑ j∈Finset.range (k+4),X j*lsSlope w V (bump j)=lsSlope w V X := by
  simp only [lsSlope,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  have he := Finset.mem_Ico.mp hl
  let c := w r*(V l-freeEdge V k (lip r))/2
  have hf (j) : X j*(c*(bump j l-linGate (bump j) k (lip r)))=
      c*(X j*bump j l-X j*linGate (bump j) k (lip r)) := by ring
  change ∑ j∈Finset.range (k+4),X j*(c*(bump j l-linGate (bump j) k (lip r)))=_
  simp_rw [hf]
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,bump_gate,bump_value X (by omega)]

end NormalForm

section BalancedLaw

variable {A : OrderedLoud} {V U : ℕ → ℝ} {k i j m l : ℕ} {C u t : ℝ}

variable {w : Slot k → ℝ}

theorem balance_iff (hw : distribution w) (V : ℕ → ℝ) :
    balanced w V ↔ lsSolves w V := by
  constructor
  · intro hb U
    have he : lsSlope w V (U-V)=0 := by
      rw [←normals_expand]
      exact Finset.sum_eq_zero fun j hj =>
        mul_eq_zero_of_right _ (hb j (Finset.mem_range.mp hj))
    rw [ls_diagonal w V U,he,add_zero]
    exact le_add_of_nonneg_right (shift_sign hw V U)
  intro hs j _
  have he := ls_diagonal w V (bump j+V)
  rw [add_sub_cancel_right] at he
  linarith only [he,solves_difference hw hs (bump j+V)]

theorem finite_dual (k : ℕ) (C : ℝ) :
    C≤leastLoud k ↔
    ∃ (w : Slot k → ℝ) (V : ℕ → ℝ),distribution w ∧ balanced w V ∧ C≤lsFee w V := by
  constructor
  · intro hc
    obtain ⟨w,hw⟩ := exact_minorant k
    obtain ⟨V,hV⟩ := ls_minimum hw (loud_band k).1
    exact ⟨w,V,hw.1,(balance_iff hw.1 V).2 hV,hc.trans (hw.2 V)⟩
  rintro ⟨w,V,hw,hb,hf⟩
  exact dual_bound (w:=w) ⟨hw,fun U => hf.trans ((balance_iff hw V).1 hb U)⟩

theorem direct_certificate (hw : distribution w) (hb : balanced w V)
    (h : ∀ r : Slot k,quadRow V r≤C) :
    lsFee w V≤leastLoud k ∧ leastLoud k≤C ∧ ∃ A,pricedWindows A k C :=
  ⟨(finite_dual k _).2 ⟨w,V,hw,hb,le_rfl⟩,
    free_floor ((slot_iff _ _ _).2 h),reorder_price ((slot_iff _ _ _).2 h)⟩

theorem stationary_optimal (hw : distribution w) (hb : balanced w V)
    (h : ∀ r : Slot k,quadRow V r≤lsFee w V) :
    leastLoud k=lsFee w V :=
  le_antisymm (direct_certificate hw hb h).2.1 (direct_certificate hw hb h).1

theorem finite_issued (hw : distribution w) (hb : balanced w V) (n : ℕ)
    (h : ∀ r : Slot k,quadRow V r≤lsFee w V+pix (n+2)) (s : Bool) :
    gridAffordable true s (copies s ((k+1)*16*(n+6)+1)) (2*sliceSize s k)
      (k+4) (n+14) (lsFee w V+pix n) :=
  (issued_tables hw n (V:=V)
    ⟨(balance_iff hw V).1 hb,(slot_iff _ _ _).2 h⟩ s).2.2.2

end BalancedLaw

end Feedback

#print axioms Feedback.ls_start_pos
#print axioms Feedback.start_distribution
#print axioms Feedback.start_minorant
#print axioms Feedback.solves_difference
#print axioms Feedback.solves_unique
#print axioms Feedback.square_transfer
#print axioms Feedback.fee_transfer
#print axioms Feedback.forward_width
#print axioms Feedback.solver_cap
#print axioms Feedback.growth_test
#print axioms Feedback.promote_distribution
#print axioms Feedback.promote_fee
#print axioms Feedback.minorant_low
#print axioms Feedback.promote_grows
#print axioms Feedback.trial_bound
#print axioms Feedback.trial_limit
#print axioms Feedback.trial_extension
#print axioms Feedback.accepted
#print axioms Feedback.slot_solver
#print axioms Feedback.dyadic_solver
#print axioms Feedback.issued_tables
#print axioms Feedback.dual_to_device
#print axioms Feedback.gate_diff
#print axioms Feedback.ls_diagonal
#print axioms Feedback.bump_value
#print axioms Feedback.bump_gate
#print axioms Feedback.normals_expand
#print axioms Feedback.balance_iff
#print axioms Feedback.finite_dual
#print axioms Feedback.direct_certificate
#print axioms Feedback.stationary_optimal
#print axioms Feedback.finite_issued
