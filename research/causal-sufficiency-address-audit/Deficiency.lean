import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Finite hidden-address audit: one common-root route family, fresh-coin row laws.
No empirical or hardware hypotheses.  Natural logarithms throughout.
-/
open Finset Real Filter Topology
noncomputable section
namespace AddressAudit

-- No hidden seed: a lottery over continuations can be pruned to a supported one.
theorem prune {B : Type*} [Fintype B] (p q : B → ℝ) (hp : ∀ b, 0 ≤ p b)
    (hm : 0 < ∑ b, p b) :
    ∃ b, 0 < p b ∧ (∑ a, p a * q a) ≤ (∑ a, p a) * q b := by
  classical
  let s := univ.filter (fun b => 0 < p b)
  have ne : s.Nonempty := by
    by_contra h
    have hz : ∀ b, p b ≤ 0 := by
      intro b
      by_contra! hb
      exact h ⟨b, mem_filter.mpr ⟨mem_univ b, hb⟩⟩
    exact hm.not_ge (sum_nonpos fun b _ => hz b)
  obtain ⟨b, hb, hmax⟩ := s.exists_max_image q ne
  refine ⟨b, (mem_filter.mp hb).2, ?_⟩
  rw [sum_mul]
  refine sum_le_sum fun a _ => ?_
  rcases (hp a).eq_or_lt with h|h
  · simp [← h]
  exact mul_le_mul_of_nonneg_left (hmax a (mem_filter.mpr ⟨mem_univ a, h⟩)) (hp a)

variable {I C T : Type*} [Fintype I] [Fintype C] [Fintype T] [DecidableEq C]

def box (g : I → C) (c : C) := univ.filter fun i => g i = c

def mass (g : I → C) (w : I → ℝ) (c : C) := ∑ i ∈ box g c, w i

def φ (x : ℝ) := x * log x

def entropy (g : I → C) (w : I → ℝ) :=
  (∑ c, φ (mass g w c)) - ∑ i, φ (w i)

def potential (c : T → I → C) (w : I → ℝ) := ∑ t, entropy (c t) w

def probSet (I : Type*) [Fintype I] : Set (I → ℝ) :=
  { w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 }

def fits (c : T → I → C) (p : T → I → ℝ) : Prop :=
  (∀ t i, 0 ≤ p t i) ∧ (∀ t y, mass (c t) (p t) y ≤ 1)

def posterior (g : I → C) (w : I → ℝ) (i : I) := w i / mass g w (g i)

theorem mass_sum (g : I → C) (w : I → ℝ) : ∑ c, mass g w c = ∑ i, w i :=
  sum_fiberwise univ g w

omit [Fintype C] in
theorem weight_le_mass (g : I → C) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (i : I) :
    w i ≤ mass g w (g i) :=
  single_le_sum (f := w) (s := box g (g i)) (fun j _ => hw j)
    (mem_filter.mpr ⟨mem_univ i, rfl⟩)

omit [Fintype C] in
theorem mass_nonneg (g : I → C) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (y : C) :
    0 ≤ mass g w y := sum_nonneg (fun j _ => hw j)

omit [Fintype C] [Fintype T] in
theorem posterior_fits (c : T → I → C) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    fits c (fun t => posterior (c t) w) := by
  refine ⟨fun t i => div_nonneg (hw i) (mass_nonneg _ _ hw _), fun t y => ?_⟩
  calc
    mass (c t) (posterior (c t) w) y =
        ∑ i ∈ box (c t) y, w i * (mass (c t) w y)⁻¹ := by
      apply sum_congr rfl
      intro i hi
      simp only [posterior, div_eq_mul_inv, (mem_filter.mp hi).2]
    _ = mass (c t) w y * (mass (c t) w y)⁻¹ := (sum_mul _ _ _).symm
    _ ≤ 1 := by
      by_cases h : mass (c t) w y = 0
      · simp [h]
      rw [mul_inv_cancel₀ h]

theorem entropy_rows (g : I → C) (w : I → ℝ) :
    entropy g w = ∑ i, w i * (log (mass g w (g i)) - log (w i)) := by
  unfold entropy
  simp_rw [mul_sub, sum_sub_distrib]
  congr 1
  rw [← sum_fiberwise univ g (fun i => w i * log (mass g w (g i)))]
  refine sum_congr rfl fun c _ => ?_
  unfold φ
  rw [show mass g w c = ∑ i ∈ box g c, w i from rfl, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.mp hi).2]
  rfl

-- A Gibbs/log-sum inequality with sub-probability rows.  Zero weights are legal.
theorem cross_row {x m y : ℝ} (hx : 0 ≤ x) (hm : x ≤ m) (hy : 0 < y) :
    x * log y + x * (log m - log x) ≤ m*y - x := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]
    simp only [zero_mul, add_zero, sub_zero]
    exact mul_nonneg (h.trans_le hm) hy.le
  have hm' := h.trans_le hm
  have h1 := Real.log_le_sub_one_of_pos (div_pos (mul_pos hm' hy) h)
  rw [Real.log_div (mul_pos hm' hy).ne' h.ne', Real.log_mul hm'.ne' hy.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 h.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ h.ne', mul_one] at h2
  linarith

theorem entropy_bound (g : I → C) (w p : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hp : ∀ i, 0 < p i) (hrow : ∀ y, mass g p y ≤ 1) :
    (∑ i, w i * log (p i)) + entropy g w ≤ 0 := by
  rw [entropy_rows, ← sum_add_distrib]
  refine (sum_le_sum (s := univ) fun i _ =>
    cross_row (hw i) (weight_le_mass g w hw i) (hp i)).trans ?_
  rw [sum_sub_distrib, sub_nonpos, ← mass_sum g w]
  rw [← sum_fiberwise univ g (fun i => mass g w (g i) * p i)]
  refine sum_le_sum fun y _ => ?_
  have h := mul_le_mul_of_nonneg_left (hrow y) (mass_nonneg g w hw y)
  rw [mul_one] at h
  refine le_trans (le_of_eq ?_) h
  unfold mass
  rw [mul_sum]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

-- One policy, every hidden address. A different optimizing prior at each
-- round would give a different (generally false) value.
theorem converse (c : T → I → C) (w : I → ℝ) (hw : w ∈ probSet I)
    (p : T → I → ℝ) (hp : fits c p) (s : ℝ) (hs : ∀ i, s ≤ ∏ t, p t i) :
    s ≤ exp (-potential c w) := by
  rcases le_or_gt s 0 with h|h
  · exact h.trans (exp_pos _).le
  have hpos : ∀ t i, 0 < p t i := by
    intro t i
    exact lt_of_le_of_ne' (hp.1 t i)
      (prod_ne_zero_iff.mp (h.trans_le (hs i)).ne' t (mem_univ t))
  rw [← Real.log_le_iff_le_exp h, le_neg_iff_add_nonpos_right]
  have hlog : log s ≤ ∑ i, w i * ∑ t, log (p t i) := by
    calc
      log s = ∑ i, w i * log s := by rw [← sum_mul, hw.2, one_mul]
      _ ≤ _ := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw.1 i)
        have h' := Real.log_le_log h (hs i)
        rw [Real.log_prod fun t _ => (hpos t i).ne'] at h'
        exact h'
  refine (add_le_add_left hlog _).trans ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  unfold potential
  rw [← sum_add_distrib]
  exact sum_nonpos fun t _ => entropy_bound _ w (p t) hw.1 (hpos t) (hp.2 t)


theorem φ_scale (a x : ℝ) : φ (a*x) = a * φ x + (a * log a) * x := by
  by_cases ha : a = 0
  · simp [ha, φ]
  by_cases hx : x = 0
  · simp [hx, φ]
  unfold φ
  rw [Real.log_mul ha hx]
  ring

theorem entropy_scale (g : I → C) (w : I → ℝ) (a : ℝ) :
    entropy g (fun i => a * w i) = a * entropy g w := by
  have e (y : C) : mass g (fun i => a * w i) y = a * mass g w y :=
    (mul_sum _ _ _).symm
  unfold entropy
  simp_rw [e, φ_scale, sum_add_distrib, ← mul_sum, mass_sum]
  ring

theorem potential_scale (c : T → I → C) (w : I → ℝ) (a : ℝ) :
    potential c (fun i => a * w i) = a * potential c w := by
  unfold potential
  simp_rw [entropy_scale, mul_sum]

def face (S : Finset I) : Set (I → ℝ) :=
  {w | w ∈ probSet I ∧ ∀ j, j ∉ S → w j = 0}

theorem exists_face_opt (c : T → I → C) (S : Finset I) (hS : S.Nonempty) :
    ∃ w ∈ face S, IsMaxOn (potential c) (face S) w := by
  classical
  have heq : probSet I = Set.Icc (0 : I → ℝ) 1 ∩ {w : I → ℝ | ∑ i, w i = 1} := by
    ext w
    constructor
    · intro h
      refine ⟨⟨h.1, fun i => ?_⟩, h.2⟩
      change w i ≤ 1
      exact (single_le_sum (f := w) (fun j _ => h.1 j) (mem_univ i)).trans_eq h.2
    · intro h
      exact ⟨h.1.1, h.2⟩
  have hc : IsCompact (probSet I) := by
    rw [heq]
    exact isCompact_Icc.inter_right
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  have hface : IsCompact (face S) := by
    have he : face S = probSet I ∩ ⋂ j ∉ S, {w : I → ℝ | w j = 0} := by
      ext w
      simp [face]
    rw [he]
    exact hc.inter_right (isClosed_iInter fun j =>
      isClosed_iInter fun _ => isClosed_eq (continuous_apply j) continuous_const)
  have hn : (face S).Nonempty := by
    obtain ⟨i,hi⟩ := hS
    refine ⟨fun j => if j = i then 1 else 0, ⟨fun j => ?_, ?_⟩, ?_⟩
    · dsimp
      split <;> norm_num
    · simp
    · intro j hj
      simp [show j ≠ i by rintro rfl; contradiction]
  have hf : Continuous (potential c) := by
    unfold potential entropy
    apply continuous_finsetSum
    intro t _
    refine Continuous.sub (continuous_finsetSum _ fun y _ => ?_)
      (continuous_finsetSum _ fun i _ => Real.continuous_mul_log.comp (continuous_apply i))
    exact Real.continuous_mul_log.comp
      (continuous_finsetSum (box (c t) y) fun i _ => continuous_apply i)
  exact hface.exists_isMaxOn hn hf.continuousOn

variable [DecidableEq I]

def perturb (w : I → ℝ) (i : I) (s : ℝ) (j : I) :=
  w j + if j = i then s else 0

omit [Fintype C] in
theorem mass_perturb (g : I → C) (w : I → ℝ) (i : I) (s : ℝ) (y : C) :
    mass g (perturb w i s) y = mass g w y + if y = g i then s else 0 := by
  simp [mass, perturb, sum_add_distrib, box, eq_comm]

theorem perturb_bound (c : T → I → C) (w : I → ℝ) {S : Finset I} (hf : w ∈ face S)
    (hm : IsMaxOn (potential c) (face S) w) (i : I) (hi : i ∈ S) {s : ℝ} (hs : 0 < s) :
    potential c (perturb w i s) - potential c w ≤ s * potential c w := by
  have hw := hf.1
  have h : 0 < 1 + s := by linarith
  have hn : (fun j => (1+s)⁻¹ * perturb w i s j) ∈ probSet I := by
    constructor
    · intro j
      refine mul_nonneg (inv_nonneg.mpr h.le) (add_nonneg (hw.1 _) ?_)
      split
      · exact hs.le
      exact le_rfl
    · rw [← mul_sum]
      have hz : ∑ j, perturb w i s j = 1 + s := by
        simp [perturb, sum_add_distrib, hw.2]
      rw [hz, inv_mul_cancel₀ h.ne']
  have hn' : (fun j => (1+s)⁻¹ * perturb w i s j) ∈ face S := by
    refine ⟨hn, fun j hj => ?_⟩
    simp [perturb, hf.2 j hj, show j ≠ i by rintro rfl; contradiction]
  have hmax := hm hn'
  change potential c (fun j => (1+s)⁻¹ * perturb w i s j) ≤ potential c w at hmax
  rw [potential_scale, inv_mul_le_iff₀ h] at hmax
  linarith

theorem φ_increment {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (i : ι) (s : ℝ) :
    (∑ j, φ (w j + if j = i then s else 0)) - ∑ j, φ (w j) =
      φ (w i+s) - φ (w i) := by
  rw [← sum_sub_distrib, sum_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  · simp

def gain (m u s : ℝ) := φ (m+s) - φ m - (φ (u+s) - φ u)

theorem perturb_gain (c : T → I → C) (w : I → ℝ) (i : I) (s : ℝ) :
    potential c (perturb w i s) - potential c w =
      ∑ t, gain (mass (c t) w (c t i)) (w i) s := by
  unfold potential
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  unfold entropy gain
  simp_rw [mass_perturb]
  unfold perturb
  rw [sub_sub_sub_comm, φ_increment, φ_increment]

theorem gain_zero_nonneg {m s : ℝ} (hm : 0 ≤ m) (hs : 0 < s) :
    0 ≤ gain m 0 s := by
  rcases hm.eq_or_lt with h|h
  · simp [← h, gain]
  have h1 := mul_le_mul_of_nonneg_left (Real.log_le_log h (le_add_of_nonneg_right hs.le)) h.le
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_log hs (le_add_of_nonneg_left hm)) hs.le
  simp only [gain, φ, zero_add, zero_mul]
  linarith

theorem φ_tangent {x z : ℝ} (hx : 0 < x) (hz : 0 ≤ z) :
    φ x + (z - x) * (1 + log x) ≤ φ z := by
  rcases hz.eq_or_lt with h|h
  · rw [← h]
    unfold φ
    linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx h)
  rw [Real.log_div hx.ne' h.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 h.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ h.ne', mul_one] at h2
  unfold φ
  linarith

theorem gain_lower {u m s : ℝ} (hu : 0 ≤ u) (hm : 0 < m) (hs : 0 < s) :
    s * (log m - log (u+s)) ≤ gain m u s := by
  have hm' := φ_tangent hm (show 0 ≤ m+s from (add_pos hm hs).le)
  have hu' := φ_tangent (show 0 < u+s from add_pos_of_nonneg_of_pos hu hs) hu
  unfold gain
  linarith


-- An optimizing prior cannot give zero weight to an address sharing a row
-- with any positive address. This also covers disconnected information graphs.
omit [DecidableEq I] in
theorem active_or_disjoint (c : T → I → C) (w : I → ℝ) {S : Finset I} (hf : w ∈ face S)
    (hm : IsMaxOn (potential c) (face S) w) (i : I) (hi : i ∈ S) (hz : w i = 0)
    (t : T) : mass (c t) w (c t i) = 0 := by
  classical
  have hn := mass_nonneg (c t) w hf.1.1 (c t i)
  by_contra h
  have hp := lt_of_le_of_ne' hn h
  let s := exp (log (mass (c t) w (c t i)) - potential c w - 1)
  have hs : 0 < s := exp_pos _
  have hu := perturb_bound c w hf hm i hi hs
  rw [perturb_gain, hz] at hu
  have hb := single_le_sum (f := fun u => gain (mass (c u) w (c u i)) 0 s)
    (fun u _ => gain_zero_nonneg (mass_nonneg _ _ hf.1.1 _) hs) (mem_univ t)
  have hl := (gain_lower (le_refl (0:ℝ)) hp hs).trans (hb.trans hu)
  rw [zero_add] at hl
  have hc := le_of_mul_le_mul_left hl hs
  unfold s at hc
  rw [Real.log_exp] at hc
  linarith

omit [DecidableEq I] in
theorem active_score (c : T → I → C) (w : I → ℝ) {S : Finset I} (hf : w ∈ face S)
    (hm : IsMaxOn (potential c) (face S) w) (i : I) (hi : i ∈ S) (hu : 0 < w i) :
    exp (-potential c w) ≤ ∏ t, posterior (c t) w i := by
  classical
  have hp (t : T) := hu.trans_le (weight_le_mass (c t) w hf.1.1 i)
  have bd (s : ℝ) (hs : 0 < s) :
      (∑ t, (log (mass (c t) w (c t i)) - log (w i+s))) ≤ potential c w := by
    have h := perturb_bound c w hf hm i hi hs
    rw [perturb_gain] at h
    refine le_of_mul_le_mul_left (le_trans ?_ h) hs
    rw [mul_sum]
    exact sum_le_sum fun t _ => gain_lower hu.le (hp t) hs
  have hlim : Tendsto (fun s : ℝ => log (w i+s)) (𝓝[>] 0) (𝓝 (log (w i))) := by
    have h : Tendsto (fun s : ℝ => w i+s) (𝓝[>] 0) (𝓝 (w i+0)) :=
      tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    rw [add_zero] at h
    exact h.log hu.ne'
  have hbd : (∑ t, (log (mass (c t) w (c t i)) - log (w i))) ≤ potential c w :=
    le_of_tendsto (tendsto_finsetSum univ fun t _ => hlim.const_sub (log (mass (c t) w (c t i))))
      (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => bd s hs)
  have hpost (t : T) : 0 < posterior (c t) w i := div_pos hu (hp t)
  rw [← Real.le_log_iff_exp_le (prod_pos fun t _ => hpost t),
      Real.log_prod fun t _ => (hpost t).ne']
  have he (t : T) : log (posterior (c t) w i) =
      -(log (mass (c t) w (c t i)) - log (w i)) := by
    unfold posterior
    rw [Real.log_div hu.ne' (hp t).ne']
    ring
  simp_rw [he, sum_neg_distrib]
  exact neg_le_neg hbd

-- Complete the zero rows recursively, never choosing a different controller
-- for different hidden environments in the same nonempty row.
omit [DecidableEq I] in
theorem realize_face (c : T → I → C) (B : ℝ)
    (hb : ∀ w ∈ probSet I, potential c w ≤ B) (S : Finset I) :
    ∃ p, fits c p ∧ ∀ i ∈ S, exp (-B) ≤ ∏ t, p t i := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨w,hf,hm⟩ := exists_face_opt c S hS
      let Z := S.filter (fun i => w i = 0)
      have hd : Z ⊂ S := by
        apply (ssubset_iff_of_subset (filter_subset _ _)).mpr
        obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, w i ≠ 0 by
          rw [hf.1.2]; norm_num)
        have hj : i ∈ S := by
          by_contra h
          exact hi (hf.2 i h)
        exact ⟨i,hj, fun h => hi (mem_filter.mp h).2⟩
      obtain ⟨q,hq,hscore⟩ := ih Z hd
      let p := fun t i => if mass (c t) w (c t i) = 0 then q t i else posterior (c t) w i
      have hp := posterior_fits c w hf.1.1
      refine ⟨p, ⟨?_, ?_⟩, ?_⟩
      · intro t i
        unfold p
        split
        · exact hq.1 t i
        exact hp.1 t i
      · intro t y
        by_cases hy : mass (c t) w y = 0
        · refine le_trans (le_of_eq ?_) (hq.2 t y)
          refine sum_congr rfl fun i hi => ?_
          simp only [p, (mem_filter.mp hi).2, hy, ite_true]
        refine le_trans (le_of_eq ?_) (hp.2 t y)
        refine sum_congr rfl fun i hi => ?_
        simp only [p, (mem_filter.mp hi).2, hy, ite_false]
      · intro i hi
        rcases (hf.1.1 i).eq_or_lt with h|h
        · refine le_trans (hscore i (mem_filter.mpr ⟨hi,h.symm⟩)) (le_of_eq ?_)
          refine prod_congr rfl fun t _ => ?_
          simp only [p, active_or_disjoint c w hf hm i hi h.symm t, ite_true]
        refine le_trans (Real.exp_le_exp.mpr (neg_le_neg (hb w hf.1))) ?_
        refine le_trans (active_score c w hf hm i hi h) (le_of_eq ?_)
        refine prod_congr rfl fun t _ => ?_
        have hne := (h.trans_le (weight_le_mass (c t) w hf.1.1 i)).ne'
        simp [p, hne]
    · refine ⟨fun _ _ => 0, ⟨fun _ _ => le_rfl, fun _ _ => ?_⟩, fun i hi => ?_⟩
      · simp [mass]
      exact (hS ⟨i,hi⟩).elim

-- Exact non-enumerative duality on any finite assignment of visible cells.
omit [DecidableEq I] in
theorem fixed_route_duality [Nonempty I] (c : T → I → C) :
    ∃ w ∈ probSet I, IsMaxOn (potential c) (probSet I) w ∧
      IsGreatest {s : ℝ | ∃ p, fits c p ∧ ∀ i, s ≤ ∏ t, p t i} (exp (-potential c w)) := by
  classical
  obtain ⟨w,hf,hm⟩ := exists_face_opt c univ univ_nonempty
  have hw : IsMaxOn (potential c) (probSet I) w := by
    intro v hv
    exact hm (show v ∈ face univ from ⟨hv,fun j hj => (hj (mem_univ j)).elim⟩)
  obtain ⟨p,hp,hs⟩ := realize_face c (potential c w) (fun _ hv => hw hv) univ
  refine ⟨w,hf.1,hw,⟨p,hp,fun i => hs i (mem_univ i)⟩,?_⟩
  rintro s ⟨q,hq,hqs⟩
  exact converse c w hf.1 q hq s hqs

-- Structural optimization over any nonempty finite set of labelled route diagrams.
-- A distinct least-favourable prior may apply to each diagram.
omit [DecidableEq I] in
theorem route_family_duality [Nonempty I] {R : Type*} [Fintype R] [Nonempty R]
    (c : R → T → I → C) :
    ∃ w : R → I → ℝ, (∀ r, w r ∈ probSet I ∧ IsMaxOn (potential (c r)) (probSet I) (w r)) ∧
      ∃ r, (∀ u, potential (c r) (w r) ≤ potential (c u) (w u)) ∧
        IsGreatest {s : ℝ | ∃ u p, fits (c u) p ∧ ∀ i, s ≤ ∏ t, p t i}
          (exp (-potential (c r) (w r))) := by
  classical
  choose w hw using fun r => fixed_route_duality (c r)
  obtain ⟨r,_,hr⟩ := univ.exists_min_image (fun u => potential (c u) (w u)) univ_nonempty
  refine ⟨w,fun u => ⟨(hw u).1, (hw u).2.1⟩,r,fun u => hr u (mem_univ u),
    ⟨r, (hw r).2.2.1⟩,?_⟩
  rintro s ⟨u,hu⟩
  exact ((hw u).2.2.2 hu).trans (Real.exp_le_exp.mpr (neg_le_neg (hr u (mem_univ u))))

end AddressAudit
#print axioms AddressAudit.prune
#print axioms AddressAudit.mass_sum
#print axioms AddressAudit.weight_le_mass
#print axioms AddressAudit.mass_nonneg
#print axioms AddressAudit.posterior_fits
#print axioms AddressAudit.entropy_rows
#print axioms AddressAudit.cross_row
#print axioms AddressAudit.entropy_bound
#print axioms AddressAudit.converse
#print axioms AddressAudit.φ_scale
#print axioms AddressAudit.entropy_scale
#print axioms AddressAudit.potential_scale
#print axioms AddressAudit.exists_face_opt
#print axioms AddressAudit.mass_perturb
#print axioms AddressAudit.perturb_bound
#print axioms AddressAudit.φ_increment
#print axioms AddressAudit.perturb_gain
#print axioms AddressAudit.gain_zero_nonneg
#print axioms AddressAudit.φ_tangent
#print axioms AddressAudit.gain_lower
#print axioms AddressAudit.active_or_disjoint
#print axioms AddressAudit.active_score
#print axioms AddressAudit.realize_face
#print axioms AddressAudit.fixed_route_duality
#print axioms AddressAudit.route_family_duality
