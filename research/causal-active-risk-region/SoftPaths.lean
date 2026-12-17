import RowDual

/-!
An exact test for individual positive success targets when successful
trajectories have nonnegative monomial probabilities. No convexification
across diagrams or extraneous public random tape is allowed.
-/
open Real Finset
noncomputable section
namespace SoftAudit

variable {I P R A : Type*} [Fintype I] [Fintype P] [Fintype R] [Fintype A]

def Prob (q : P → ℝ) : Prop := (∀ u, 0 ≤ q u) ∧ (∑ u, q u) = 1

def GoodPaths (k q : I → P → ℝ) : Prop :=
  (∀ i, Prob (q i)) ∧ (∀ i u, 0 < q i u → 0 < k i u)

def visits (N : P → R → A → ℕ) (q : I → P → ℝ) (i : I) (r : R) (a : A) :=
  ∑ u, q i u * (N u r a : ℝ)

def rebate (k q : I → P → ℝ) (i : I) :=
  ∑ u, q i u * (log (k i u) - log (q i u))

def path (N : P → R → A → ℕ) (p : R → A → ℝ) (k : I → P → ℝ) (i : I) (u : P) :=
  k i u * ∏ r, ∏ a, (p r a) ^ N u r a

def hit (N : P → R → A → ℕ) (p : R → A → ℝ) (k : I → P → ℝ) (i : I) :=
  ∑ u, path N p k i u

omit [Fintype I] [Fintype R] [Fintype A] in
theorem visits_nn {k q : I → P → ℝ} (hq : GoodPaths k q) (N : P → R → A → ℕ)
    (i : I) (r : R) (a : A) : 0 ≤ visits N q i r a :=
  sum_nonneg fun u _ => mul_nonneg ((hq.1 i).1 u) (Nat.cast_nonneg _)

omit [Fintype I] [Fintype P] in
theorem path_nn {k : I → P → ℝ} (hk : ∀ i u, 0 ≤ k i u)
    (N : P → R → A → ℕ) {p : R → A → ℝ} (hp : Policy p)
    (i : I) (u : P) : 0 ≤ path N p k i u :=
  mul_nonneg (hk i u) (prod_nonneg fun _ _ =>
    prod_nonneg fun _ _ => pow_nonneg (hp.1 _ _) _)

omit [Fintype I] [Fintype R] in
theorem coord_pos {k q : I → P → ℝ} (hq : GoodPaths k q)
    {N : P → R → A → ℕ} {p : R → A → ℝ} (hp : fits (visits N q) p)
    {i : I} {u : P} (hu : 0 < q i u) (r : R) (a : A) : 0 < (p r a) ^ N u r a := by
  by_cases h : N u r a = 0
  · simp [h]
  have h' : 0 < (N u r a : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  have h'' : 0 < visits N q i r a :=
    (mul_pos hu h').trans_le (single_le_sum (f:=fun v => q i v * (N v r a : ℝ))
      (fun v _ => mul_nonneg ((hq.1 i).1 v) (Nat.cast_nonneg _)) (mem_univ u))
  exact pow_pos (hp.2 _ _ _ h'') _

omit [Fintype I] in
theorem active_path {k q : I → P → ℝ} (hq : GoodPaths k q)
    {N : P → R → A → ℕ} {p : R → A → ℝ} (hp : fits (visits N q) p)
    {i : I} {u : P} (hu : 0 < q i u) : 0 < path N p k i u :=
  mul_pos (hq.2 _ _ hu) (prod_pos fun r _ =>
    prod_pos fun a _ => coord_pos hq hp hu r a)

omit [Fintype I] in
theorem log_path {k q : I → P → ℝ} (hq : GoodPaths k q)
    {N : P → R → A → ℕ} {p : R → A → ℝ} (hp : fits (visits N q) p)
    {i : I} {u : P} (hu : 0 < q i u) :
    log (path N p k i u) = log (k i u) + ∑ r, ∑ a, (N u r a : ℝ) * log (p r a) := by
  have h (r : R) : 0 < ∏ a, p r a ^ N u r a := prod_pos fun a _ => coord_pos hq hp hu r a
  unfold path
  rw [Real.log_mul (hq.2 _ _ hu).ne' (prod_pos fun r _ => h r).ne',
      Real.log_prod fun r _ => (h r).ne']
  refine congrArg (_ + ·) (sum_congr rfl fun r _ => ?_)
  rw [Real.log_prod fun a _ => (coord_pos hq hp hu r a).ne']
  simp_rw [Real.log_pow]

omit [Fintype I] in
theorem score_identity {k q : I → P → ℝ} (hq : GoodPaths k q)
    {N : P → R → A → ℕ} {p : R → A → ℝ} (hp : fits (visits N q) p) (i : I) :
    score (visits N q) (rebate k q) p i =
      ∑ u, q i u * (log (path N p k i u) - log (q i u)) := by
  have hs : (∑ r, ∑ a, visits N q i r a * log (p r a)) =
       ∑ u, q i u * ∑ r, ∑ a, (N u r a : ℝ) * log (p r a) := by
    simp only [visits, sum_mul, mul_sum, mul_assoc]
    symm
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  unfold score rebate
  rw [hs, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rcases ((hq.1 i).1 u).eq_or_lt with h|h
  · simp [← h]
  rw [log_path hq hp h]
  ring

omit [Fintype I] in
theorem gibbs {q z : P → ℝ} (hq : Prob q) (hz : ∀ u, 0 ≤ z u)
    (hc : ∀ u, 0 < q u → 0 < z u) :
    exp (∑ u, q u * (log (z u) - log (q u))) ≤ ∑ u, z u := by
  let m := ∑ u, z u
  have hm : 0 < m := by
    by_contra! h
    have hh : ∑ u, q u ≤ 0 := by
      refine sum_nonpos fun u _ => le_of_not_gt fun hp => ?_
      exact h.not_gt ((hc u hp).trans_le (single_le_sum (f:=z) (fun u _ => hz u) (mem_univ u)))
    linarith [hq.2]
  have ht (u : P) :
      q u * (log (z u) - log (q u)) - q u * log m ≤ z u / m - q u := by
    rcases (hq.1 u).eq_or_lt with h|h
    · simpa [← h] using div_nonneg (hz u) hm.le
    have hz' := hc u h
    have hsum : q u ≤ 1 :=
      (single_le_sum (f:=q) (fun u _ => hq.1 u) (mem_univ u)).trans_eq hq.2
    have h1 := cross_term h.le hsum (div_nonneg hz'.le hm.le) (fun _ => div_pos hz' hm)
    rw [div_one,one_mul,Real.log_div hz'.ne' hm.ne'] at h1
    linarith
  apply (Real.le_log_iff_exp_le hm).mp
  have hb := sum_le_sum (s:=univ) fun u _ => ht u
  rw [sum_sub_distrib, ← sum_mul, hq.2, one_mul, sum_sub_distrib, hq.2] at hb
  have hnorm : ∑ u, z u / m = 1 := by
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hm.ne'
  rw [hnorm] at hb
  linarith

omit [Fintype I] in
theorem posterior_witness {k : I → P → ℝ} (hk : ∀ i u, 0 ≤ k i u)
    {N : P → R → A → ℕ} {p : R → A → ℝ} (hp : Policy p)
    (hh : ∀ i, 0 < hit N p k i) :
    ∃ q, GoodPaths k q ∧ fits (visits N q) p ∧
      ∀ i, score (visits N q) (rebate k q) p i = log (hit N p k i) := by
  let q := fun i u => path N p k i u / hit N p k i
  have hnn (i : I) (u : P) : 0 ≤ q i u := div_nonneg (path_nn hk N hp i u) (hh i).le
  have hpos {i : I} {u : P} (h : 0 < q i u) : 0 < path N p k i u := by
    exact (div_pos_iff_of_pos_right (hh i)).mp h
  have hq : GoodPaths k q := by
    refine ⟨fun i => ⟨hnn i, ?_⟩, fun i u h => ?_⟩
    · unfold q
      simp only [div_eq_mul_inv, ← sum_mul]
      exact mul_inv_cancel₀ (hh i).ne'
    · exact (hk i u).lt_of_ne fun e => (hpos h).ne' (by simp [path,← e])
  have hg : fits (visits N q) p := by
    refine ⟨hp, fun i r a hv => ?_⟩
    refine (hp.1 _ _).lt_of_ne fun he => hv.not_ge ?_
    refine sum_nonpos fun u _ => ?_
    rcases (hnn i u).eq_or_lt with h|h
    · simp [← h]
    by_cases e : N u r a = 0
    · simp [e]
    have nz := (mul_ne_zero_iff.mp (hpos h).ne').2
    have nz' := prod_ne_zero_iff.mp (prod_ne_zero_iff.mp nz r (mem_univ r)) a (mem_univ a)
    exact (nz' (by rw [← he, zero_pow e])).elim
  refine ⟨q,hq,hg,fun i => ?_⟩
  rw [score_identity hq hg]
  calc
    _ = ∑ u, q i u * log (hit N p k i) := by
      refine sum_congr rfl fun u _ => ?_
      rcases (hnn i u).eq_or_lt with h|h
      · simp [← h]
      have he : log (q i u) = log (path N p k i u) - log (hit N p k i) :=
        Real.log_div (hpos h).ne' (hh i).ne'
      rw [he, sub_sub_cancel]
    _ = _ := by rw [← sum_mul,(hq.1 i).2,one_mul]

omit [Fintype I] in
theorem hit_closed (k : I → P → ℝ) (N : P → R → A → ℕ) :
    IsClosed {z : I → ℝ | ∃ p, Policy p ∧ ∀ i, exp (z i) ≤ hit N p k i} := by
  let S := {p : R → A → ℝ | Policy p}
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (policy_compact (R:=R) (A:=A))
  let F : Set (S × (I → ℝ)) :=
    ⋂ i, {u : S × (I → ℝ) | exp (u.2 i) ≤ hit N u.1.1 k i}
  have hF : IsClosed F := by
    apply isClosed_iInter
    intro i
    apply isClosed_le
    · exact Real.continuous_exp.comp ((continuous_apply i).comp continuous_snd)
    · unfold hit path
      refine continuous_finsetSum _ fun u _ => continuous_const.mul ?_
      refine continuous_finsetProd _ fun r _ => continuous_finsetProd _ fun a _ => ?_
      exact ((continuous_apply a).comp ((continuous_apply r).comp
        (continuous_subtype_val.comp continuous_fst))).pow _
  have he : {z : I → ℝ | ∃ p, Policy p ∧ ∀ i, exp (z i) ≤ hit N p k i} = Prod.snd '' F := by
    ext z
    constructor
    · rintro ⟨p,hp,h⟩
      exact ⟨(⟨p,hp⟩,z), Set.mem_iInter.mpr h,rfl⟩
    · rintro ⟨⟨p,y⟩,hu,rfl⟩
      exact ⟨p.1,p.2,Set.mem_iInter.mp hu⟩
  rw [he]
  exact isClosedMap_snd_of_compactSpace _ hF

/-- A common successful-path witness comes before the universal weight.
The right hand side uses weighted visit counts, not an optimized controller. -/
theorem soft_region {k : I → P → ℝ} (hk : ∀ i u, 0 ≤ k i u)
    (N : P → R → A → ℕ) (s : I → ℝ) (hs : ∀ i, 0 < s i) :
    (∃ p, Policy p ∧ ∀ i, s i ≤ hit N p k i) ↔
    ∃ q, GoodPaths k q ∧ ∀ w : I → ℝ, (∀ i, 0 < w i) →
     ∑ i, w i * log (s i) ≤
      ∑ i, w i * score (visits N q) (rebate k q) (propLaw (visits N q) w) i := by
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨q,hq,hg,he⟩ := posterior_witness hk hp (fun i => (hs i).trans_le (h i))
    refine ⟨q,hq,dual_upper (visits_nn hq N)
      (d:=rebate k q) (x:=fun i => log (s i)) ⟨p,hg,fun i => ?_⟩⟩
    rw [he]
    exact Real.log_le_log (hs i) (h i)
  · rintro ⟨q,hq,h⟩
    have hz := dual_lower (visits_nn hq N) (d:=rebate k q) (x:=fun i => log (s i)) h
    have hsub : attainable (visits N q) (rebate k q) ⊆
        {z : I → ℝ | ∃ p, Policy p ∧ ∀ i, exp (z i) ≤ hit N p k i} := by
      rintro z ⟨p,hp,hu⟩
      refine ⟨p,hp.1,fun i => (Real.exp_le_exp.mpr (hu i)).trans ?_⟩
      rw [score_identity hq hp]
      exact gibbs (hq.1 i) (path_nn hk N hp.1 i) fun _ ht => active_path hq hp ht
    obtain ⟨p,hp,hb⟩ := closure_minimal hsub (hit_closed k N) hz
    refine ⟨p,hp,fun i => ?_⟩
    simpa only [Real.exp_log (hs i)] using hb i

#print axioms visits_nn
#print axioms path_nn
#print axioms coord_pos
#print axioms active_path
#print axioms log_path
#print axioms score_identity
#print axioms gibbs
#print axioms posterior_witness
#print axioms hit_closed
#print axioms soft_region
end SoftAudit
