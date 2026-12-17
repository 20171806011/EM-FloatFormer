import TwoFreeWindows

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section LoudCurve

variable {A : OrderedLoud} {V U : ℕ → ℝ} {k i j m l : ℕ} {C u t : ℝ}

variable {w : Slot k → ℝ}

def quadShift (V U : ℕ → ℝ) (k i j : ℕ) :=
  (∑ l∈winset i,(V l-U l-(freeEdge V k j-freeEdge U k j))^2)/4

def lsShift (w : Slot k → ℝ) (V U : ℕ → ℝ) :=
  ∑ r : Slot k,w r*quadShift V U k r.1.val (lip r)

theorem quad_identity (V U : ℕ → ℝ) (r : Slot k) (u : ℝ) :
    quadRow (fun j => (1-u)*V j+u*U j) r=(1-u)*quadRow V r+u*quadRow U r-
      u*(1-u)*quadShift V U k r.1.val (lip r) := by
  unfold quadRow freePane quadShift
  rw [free_linear]
  simp only [←mul_div_assoc,Finset.mul_sum,←add_div,←sub_div,←Finset.sum_add_distrib,
    ←Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem ls_identity (V U : ℕ → ℝ) (w : Slot k → ℝ) (u : ℝ) :
    lsFee w (fun j => (1-u)*V j+u*U j)=(1-u)*lsFee w V+u*lsFee w U-
      u*(1-u)*lsShift w V U := by
  simp only [lsFee,lsShift,Finset.mul_sum,←Finset.sum_add_distrib,
    ←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [quad_identity]
  ring

theorem shift_sign (hw : distribution w) (V U : ℕ → ℝ) :
    0≤lsShift w V U :=
  Finset.sum_nonneg fun r _ =>
    mul_nonneg (hw.1 r) (by unfold quadShift;positivity)

theorem line_stationary {x y q : ℝ} (hq : 0≤q)
    (h : ∀ u : ℝ,x≤(1-u)*x+u*y-u*(1-u)*q) : y=x+q := by
  have hp : 0<q+1 := by linarith
  have he := h ((x+q-y)/(q+1))
  field_simp at he
  by_contra hn
  linarith only [he,sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]

theorem ls_exact (h : minorant w (leastLoud k)) (hV : freePrice V k (leastLoud k))
    (U : ℕ → ℝ) :
    lsFee w U=leastLoud k+lsShift w V U := by
  have hv := le_antisymm (average_bound h.1 hV) (h.2 V)
  apply line_stationary (shift_sign h.1 _ _)
  intro u
  have he := h.2 (fun j => (1-u)*V j+u*U j)
  rwa [ls_identity,hv] at he

end LoudCurve

section WeightedBridge

variable {A : OrderedLoud} {V U : ℕ → ℝ} {k i j m l : ℕ} {C u t : ℝ}

variable {w : Slot k → ℝ}

theorem slot_bounds (r : Slot k) :
    r.1.val≤k ∧ r.1.val≤lip r ∧ lip r≤r.1.val+1 := by
  unfold lip
  split <;> omega

theorem ls_bridge (h : minorant w C) (hc : 0<C) (V U : ℕ → ℝ) (m : ℕ) :
    ∃ r : Slot k,0<w r ∧ bridges k m (lip r) ∧
      C*quadShift V U k r.1.val (lip r)≤4*lsShift w V U := by
  let f (r : Slot k) := quadRow (stepLoud m).v r
  let R (r : Slot k) := quadShift V U k r.1.val (lip r)
  have hs := shift_sign h.1 V U
  have ht : C≤∑ r,w r*f r := h.2 _
  obtain ⟨a,hv⟩ : ∃ a,0<w a*f a := by
    by_contra! hn
    exact (not_le.mpr (hc.trans_le ht)) (Finset.sum_nonpos fun i _ => hn i)
  have ha₁ : 0<w a := lt_of_le_of_ne (h.1.1 a) (by
    intro he;rw [←he,zero_mul] at hv;exact lt_irrefl _ hv)
  have ha₂ : 0<f a := pos_of_mul_pos_right hv ha₁.le
  have edge (r : Slot k) (hp : 0<f r) : bridges k m (lip r) := by
    by_contra hn
    have hh : f r=0 := split_free (slot_bounds r).2.1 (slot_bounds r).2.2 hn
    exact (ne_of_lt hp) hh.symm
  by_contra! hn
  have hw (r : Slot k) (hr : 0<w r) (hf : 0<f r) :
      w r*f r*lsShift w V U<w r*R r*C := by
    have hh := hn r hr (edge r hf)
    have he : f r≤4 := (fee_range (stepLoud m) k r.1.val (lip r)).2
    have hu := (mul_le_mul_of_nonneg_right he hs).trans_lt hh
    linarith only [mul_lt_mul_of_pos_left hu hr]
  have hh : ∑ r,w r*f r*lsShift w V U < ∑ r,w r*R r*C := by
    refine Finset.sum_lt_sum (fun r _ => ?_) ⟨a,Finset.mem_univ _,hw a ha₁ ha₂⟩
    rcases (h.1.1 r).eq_or_lt with he|he
    · rw [←he];simp
    by_cases hf : 0<f r
    · exact (hw r he hf).le
    have hr : 0≤R r := by unfold R quadShift;positivity
    exact le_trans
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos he.le (le_of_not_gt hf)) hs)
      (by positivity)
  rw [←Finset.sum_mul,←Finset.sum_mul] at hh
  change _ < lsShift w V U*C at hh
  linarith only [hh,mul_le_mul_of_nonneg_right ht hs]

end WeightedBridge

section WeightedRegular

variable {A : OrderedLoud} {V U : ℕ → ℝ} {k i j m l : ℕ} {C u t : ℝ}

variable {w : Slot k → ℝ}

theorem shift_neighbors (V U : ℕ → ℝ) (hl : i≤j) (hr : j≤ i+1) (hj : 0<j) (hk : j≤k) :
    quadShift V U k (j-1) j=quadShift V U k i j ∧
    quadShift V U k j j=quadShift V U k i j := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have ht : quadShift V U k l (l+1)=quadShift V U k (l+1) (l+1) := by
    simp only [quadShift,expand_four,freeEdge,gateForm,
      ite_eq_right (show l+1≠0 by omega),ite_eq_left hk,Nat.add_sub_cancel]
    ring
  rcases show i=l ∨ i=l+1 by omega with rfl|rfl
  · exact ⟨rfl,ht.symm⟩
  exact ⟨ht,rfl⟩

theorem shift_residual {R : ℝ} (hc : 0<C) (hr : 0≤R)
    (hp : C*quadShift V U k i j≤4*R) (h₁ : i≤l) (h₂ : l≤ i+3) :
    |V l-U l-(freeEdge V k j-freeEdge U k j)|≤4*√(R/C) := by
  have h : (V l-U l-(freeEdge V k j-freeEdge U k j))^2≤
      ∑ n∈winset i,(V n-U n-(freeEdge V k j-freeEdge U k j))^2 := by
    exact Finset.single_le_sum (f:=fun n => (V n-U n-(freeEdge V k j-freeEdge U k j))^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_Ico.mpr ⟨h₁,by omega⟩)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity),←mul_div_assoc,
    le_div_iff₀ hc]
  unfold quadShift at hp
  linarith only [hp,mul_le_mul_of_nonneg_right h hc.le]

theorem ls_regular (h : minorant w C) (hc : 0<C) (V U : ℕ → ℝ) (m : ℕ)
    (hm : m≤k+3) : |V m-U m|≤8*((m:ℝ)+1)*√(lsShift w V U/C) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    obtain ⟨r,_,hj,hp⟩ := ls_bridge h hc V U m
    let i := r.1.val
    let j := lip r
    have hi : i≤k := (slot_bounds r).1
    have hl : i≤j := (slot_bounds r).2.1
    have hr : j≤ i+1 := (slot_bounds r).2.2
    change bridges k m j at hj
    change C*quadShift V U k i j≤_ at hp
    unfold bridges at hj
    have hs := shift_sign h.1 V U
    let q := √(lsShift w V U/C)
    have hq : 0≤q := Real.sqrt_nonneg _
    have hv : 4*q≤8*((m:ℝ)+1)*q := by
      linarith only [hq,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hq]
    by_cases hz : j=0
    · have he := shift_residual hc hs hp (l:=m) (by omega) (by omega)
      simpa only [hz,freeEdge,gateForm,ite_true,sub_self,sub_zero] using he.trans hv
    by_cases hz' : k<j
    · have he := shift_residual hc hs hp (l:=m) (by omega) (by omega)
      simpa only [freeEdge,gateForm,ite_eq_right hz,ite_eq_right (not_le.mpr hz'),
        sub_self,sub_zero] using he.trans hv
    obtain ⟨h₀,h₁⟩ := shift_neighbors V U (k:=k) hl hr (by omega) (by omega)
    have hx := shift_residual hc hs
      (show C*quadShift V U k (j-1) j≤4*lsShift w V U by rw [h₀];exact hp)
      (l:=j-1) le_rfl (by omega)
    have hy := shift_residual hc hs
      (show C*quadShift V U k j j≤4*lsShift w V U by rw [h₁];exact hp)
      (l:=m) (by omega) (by omega)
    have hw := ih (j-1) (by omega) (by omega)
    have ht : ((j-1:ℕ):ℝ)+1≤m := by
      exact_mod_cast (show j-1+1≤m by omega)
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp hx,abs_le.mp hy,abs_le.mp hw,
      mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg (lsShift w V U/C))]

end WeightedRegular

section Coercive

variable {A : OrderedLoud} {V U : ℕ → ℝ} {k i j m l : ℕ} {C u t : ℝ}

variable {w : Slot k → ℝ}

theorem ls_point (h : minorant w C) (hc : 0<C) (V U : ℕ → ℝ) (m : ℕ)
    (hm : m<k+4) :
    |V m-U m| ≤ 8*((k:ℝ)+4)*√(lsShift w V U/C) := by
  refine (ls_regular h hc V U m (by omega)).trans ?_
  have ht : (m:ℝ)+1≤(k:ℝ)+4 := by exact_mod_cast (show m+1≤k+4 by omega)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num))
    (Real.sqrt_nonneg _)

theorem ls_coercive (h : minorant w C) (hc : 0<C) (V U : ℕ → ℝ) :
    C*(∑ m∈Finset.range (k+4),(V m-U m)^2)≤64*((k:ℝ)+4)^3*lsShift w V U := by
  have hs := shift_sign h.1 V U
  have hh (m) (hm : m∈Finset.range (k+4)) :
      (V m-U m)^2≤64*((k:ℝ)+4)^2*(lsShift w V U/C) := by
    have hv := pow_le_pow_left₀ (abs_nonneg _)
      (ls_point h hc V U m (Finset.mem_range.mp hm)) 2
    rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity)] at hv
    linarith only [hv]
  have ht := Finset.sum_le_sum hh
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at ht
  push_cast at ht
  field_simp at ht
  linarith only [ht]

theorem free_unique (hV : freePrice V k (leastLoud k))
    (hU : freePrice U k (leastLoud k)) (m : ℕ) (hm : m<k+4) : V m=U m := by
  obtain ⟨w,h⟩ := exact_minorant k
  have he := ls_exact h hV U
  have hh : lsShift w V U=0 := le_antisymm
    (by linarith only [he,average_bound h.1 hU]) (shift_sign h.1 V U)
  have ht := ls_point h (loud_band k).1 V U m hm
  rw [hh,zero_div,Real.sqrt_zero,mul_zero] at ht
  exact sub_eq_zero.mp (abs_nonpos_iff.mp ht)

theorem edge_width {R : ℝ} (hw : ∀ m,m<k+4 → |V m-U m|≤R) (i : ℕ) :
    |freeEdge V k i-freeEdge U k i|≤R := by
  have h₀ : 0≤R := (abs_nonneg _).trans (hw 0 (by omega))
  unfold freeEdge gateForm
  split_ifs
  · rwa [sub_self,abs_zero]
  · apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp (hw (i-1) (by omega)),
      abs_le.mp (hw (i-1+4) (by omega))]
  rwa [sub_self,abs_zero]

theorem slot_shift_cap {R : ℝ} (hw : ∀ m,m<k+4 → |V m-U m|≤R) (r : Slot k) :
    quadShift V U k r.1.val (lip r)≤4*R^2 := by
  let i := r.1.val
  have hi : i≤k := (slot_bounds r).1
  have hh (l) (hl : l∈winset i) :
      (V l-U l-(freeEdge V k (lip r)-freeEdge U k (lip r)))^2≤(2*R)^2 := by
    have he := Finset.mem_Ico.mp hl
    have hp := hw l (by omega)
    have ht := edge_width hw (lip r)
    rw [←sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp hp,abs_le.mp ht]
  have hv := Finset.sum_le_sum hh
  rw [Finset.sum_const,winset_card,nsmul_eq_mul] at hv
  unfold quadShift
  unfold i at hv
  push_cast at hv
  linarith only [hv]

theorem ls_single_cap (h : minorant w C) (hc : 0<C) (V U : ℕ → ℝ) (r : Slot k) :
    C*quadShift V U k r.1.val (lip r)≤256*((k:ℝ)+4)^2*lsShift w V U := by
  have hs := shift_sign h.1 V U
  have ht := slot_shift_cap (ls_point h hc V U) r
  rw [mul_pow,Real.sq_sqrt (by positivity)] at ht
  field_simp at ht
  linarith only [ht]

end Coercive

section WeightedMinimum

variable {A : OrderedLoud} {V U : ℕ → ℝ} {k i j m l : ℕ} {C u t : ℝ}

variable {w : Slot k → ℝ}

theorem ls_continuous (w : Slot k → ℝ) : Continuous (lsFee w) := by
  unfold lsFee
  apply continuous_finsetSum
  intro r _
  apply Continuous.const_mul
  exact (q_continuous k r.1.val (lip r)).comp
    (continuous_const.prodMk continuous_id)

theorem ls_congr (w : Slot k → ℝ) (he : ∀ m,m<k+4 → V m=U m) :
    lsFee w V=lsFee w U := by
  apply Finset.sum_congr rfl
  intro r _
  have ht : freeEdge V k (lip r)=freeEdge U k (lip r) := by
    unfold freeEdge gateForm
    split_ifs
    · rfl
    · dsimp only
      rw [he (lip r-1) (by omega),he (lip r-1+4) (by omega)]
    rfl
  unfold quadRow freePane
  rw [ht]
  congr 2
  apply Finset.sum_congr rfl
  intro l hl
  have hs := Finset.mem_Ico.mp hl
  rw [he l (by omega)]

theorem flat_upper (hw : distribution w) : lsFee w flatLoud.v≤1/2 := by
  have hh := average_bound hw (from_ordered (flat_price k))
  nlinarith only [hh,span_range]

theorem ls_level_bound (h : minorant w C) (hc : 0<C) (hV : lsFee w V≤1/2)
    (m : ℕ) (hm : m<k+4) :
    |V m-middle|≤8*((k:ℝ)+4)*√(2/C) := by
  have ht := h.2 (fun j => (1-1/2)*V j+1/2*flatLoud.v j)
  rw [ls_identity] at ht
  have hs : lsShift w V flatLoud.v≤2 := by
    linarith only [ht,hc,hV,flat_upper h.1]
  exact (ls_point h hc V flatLoud.v _ hm).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right hs hc.le)) (by positivity))

theorem ls_minimum (h : minorant w C) (hc : 0<C) : ∃ V,∀ U,lsFee w V≤lsFee w U := by
  let R := 8*((k:ℝ)+4)*√(2/C)
  let S : Set (ℕ → ℝ) := Set.Icc (fun _ => middle-R) (fun _ => middle+R)
  have hr : 0≤R := by unfold R;positivity
  have hf : flatLoud.v∈S := ⟨fun _ => sub_le_self _ hr,fun _ => le_add_of_nonneg_right hr⟩
  obtain ⟨V,_,hV⟩ := (show IsCompact S from isCompact_Icc).exists_isMinOn
    ⟨_,hf⟩ (ls_continuous w).continuousOn
  refine ⟨V,fun U => ?_⟩
  rcases le_total (lsFee w U) (1/2) with hu|hu
  · let T j := if j<k+4 then U j else middle
    have he : lsFee w T=lsFee w U :=
      ls_congr w (fun m hm => by simp [T,hm])
    have ht (j) : |T j-middle|≤R := by
      unfold T
      split
      · exact ls_level_bound h hc hu j ‹_›
      rwa [sub_self,abs_zero]
    have hh : T∈S := by
      constructor
      · intro j
        change middle-R≤T j
        linarith only [abs_le.mp (ht j)]
      intro j
      change T j≤middle+R
      linarith only [abs_le.mp (ht j)]
    exact (hV hh).trans_eq he
  exact (hV hf).trans ((flat_upper h.1).trans hu)

end WeightedMinimum

end Feedback

#print axioms Feedback.quad_identity
#print axioms Feedback.ls_identity
#print axioms Feedback.shift_sign
#print axioms Feedback.line_stationary
#print axioms Feedback.ls_exact
#print axioms Feedback.slot_bounds
#print axioms Feedback.ls_bridge
#print axioms Feedback.shift_neighbors
#print axioms Feedback.shift_residual
#print axioms Feedback.ls_regular
#print axioms Feedback.ls_point
#print axioms Feedback.ls_coercive
#print axioms Feedback.free_unique
#print axioms Feedback.edge_width
#print axioms Feedback.slot_shift_cap
#print axioms Feedback.ls_single_cap
#print axioms Feedback.ls_continuous
#print axioms Feedback.ls_congr
#print axioms Feedback.flat_upper
#print axioms Feedback.ls_level_bound
#print axioms Feedback.ls_minimum
