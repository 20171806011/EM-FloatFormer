import Deficiency

/-!
An explicit fresh-randomness controller and the rank-free route representation.
Times count down: at a step t+1, the controller requests address j and writes
next cell z; a match with hidden address i=j is the only continuation event.
Missing row mass is an abort and has zero all-hit probability. The transition
graph includes per-branch hard guards, not average budgets.
-/

open Finset Real
noncomputable section
namespace AddressAudit

variable {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]

abbrev Kernel (I C : Type*) := ℕ → C → I → C → ℝ
abbrev Graph (I C : Type*) := ℕ → C → I → C → Prop

def allowed (E : Graph I C) (P : Kernel I C) : Prop :=
  (∀ t y i z, 0 ≤ P t y i z) ∧
  (∀ t y, (∑ i, ∑ z, P t y i z) ≤ 1) ∧
  (∀ t y i z, 0 < P t y i z → E t y i z)

def hit (P : Kernel I C) : ℕ → I → C → ℝ
  | 0, _, _ => 1
  | n+1, i, y => ∑ z, P n y i z * hit P n i z

def diagrams (E : Graph I C) (n : ℕ) (start : I → C) : Set (Fin n → I → C) :=
  {c | ∃ r : I → ℕ → C, (∀ i, r i n = start i) ∧
    (∀ i t, t < n → E t (r i (t+1)) i (r i t)) ∧
    ∀ (t : Fin n) i, c t i = r i (t.val+1)}

-- Backward pruning at every stage for a fixed address. The retained
-- directions are actions of the *same* policy, not history-specific coins.
omit [DecidableEq C] in
theorem prune_path (E : Graph I C) (P : Kernel I C) (hP : allowed E P)
    (i : I) (n : ℕ) (y : C) (h : 0 < hit P n i y) :
    ∃ r : ℕ → C, r n = y ∧ (∀ t, t < n → E t (r (t+1)) i (r t)) ∧
      hit P n i y ≤ ∏ t ∈ range n, ∑ z, P t (r (t+1)) i z := by
  induction n generalizing y with
  | zero =>
    exact ⟨fun _ => y, rfl, by intro t ht; omega, by simp [hit]⟩
  | succ n ih =>
    rw [hit] at h ⊢
    have hpos : 0 < ∑ z, P n y i z := by
      by_contra! hnon
      have hz (z : C) : P n y i z = 0 :=
        le_antisymm ((single_le_sum (f := P n y i) (fun a _ => hP.1 _ _ _ a)
          (mem_univ z)).trans hnon) (hP.1 _ _ _ z)
      simp [hz] at h
    obtain ⟨z,hz,hu⟩ := prune (P n y i) (hit P n i) (hP.1 n y i) hpos
    have hv : 0 < hit P n i z := pos_of_mul_pos_right (h.trans_le hu) hpos.le
    obtain ⟨r,hr,he,hb⟩ := ih z hv
    let r' := fun t => if t = n+1 then y else r t
    have hn : r' (n+1) = y := by simp [r']
    have hr' (t : ℕ) (ht : t < n+1) : r' t = r t := by simp [r', ht.ne]
    refine ⟨r',hn,?_,?_⟩
    · intro t ht
      rw [hr' t ht]
      by_cases htn : t = n
      · subst t
        rw [hn,hr]
        exact hP.2.2 n y i z hz
      rw [hr' (t+1) (by omega)]
      exact he t (by omega)
    · rw [prod_range_succ, hn, mul_comm]
      refine hu.trans (mul_le_mul_of_nonneg_left (hb.trans_eq ?_) hpos.le)
      refine prod_congr rfl fun t ht => ?_
      rw [hr' (t+1) (by have := mem_range.mp ht; omega)]

theorem kernel_to_diagram (E : Graph I C) (n : ℕ) (start : I → C)
    (P : Kernel I C) (hP : allowed E P) (s : ℝ) (hs : 0 < s)
    (hb : ∀ i, s ≤ hit P n i (start i)) :
    ∃ c ∈ diagrams E n start, ∃ p, fits c p ∧ ∀ i, s ≤ ∏ t, p t i := by
  choose r hr using fun i => prune_path E P hP i n (start i) (hs.trans_le (hb i))
  let c := fun (t : Fin n) (i : I) => r i (t.val+1)
  let p := fun (t : Fin n) (i : I) => ∑ z, P t.val (c t i) i z
  refine ⟨c, ⟨r, fun i => (hr i).1, fun i => (hr i).2.1, fun _ _ => rfl⟩, p,
    ⟨fun _ _ => sum_nonneg fun _ _ => hP.1 _ _ _ _, ?_⟩,?_⟩
  · intro t y
    refine le_trans ?_ (hP.2.1 t.val y)
    calc
      mass (c t) (p t) y = ∑ i ∈ box (c t) y, ∑ z, P t.val y i z := by
        refine sum_congr rfl fun i hi => ?_
        simp only [p, (mem_filter.mp hi).2]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => sum_nonneg fun _ _ => hP.1 _ _ _ _)
  · intro i
    refine (hb i).trans ((hr i).2.2.trans_eq ?_)
    exact (Fin.prod_univ_eq_prod_range (fun t => ∑ z, P t (r i (t+1)) i z) n).symm

def lift {n : ℕ} (r : I → ℕ → C) (p : Fin n → I → ℝ) : Kernel I C :=
  fun t y i z => if h : t < n then
    if r i (t+1) = y then (if r i t = z then p ⟨t,h⟩ i else 0) else 0
    else 0

omit [Fintype I] in
theorem lift_hit {n : ℕ} (r : I → ℕ → C) (p : Fin n → I → ℝ) (i : I)
    (l : ℕ) (hl : l ≤ n) :
    hit (lift r p) l i (r i l) =
      ∏ t ∈ range l, if h : t < n then p ⟨t,h⟩ i else 1 := by
  induction l with
  | zero => simp [hit]
  | succ l ih =>
    have h : l < n := hl
    rw [hit, prod_range_succ, dite_eq_left h, sum_eq_single (r i l)]
    · rw [ih h.le, mul_comm]
      simp [lift, h]
    · intro z _ hz
      simp [lift, h, Ne.symm hz]
    · simp

theorem diagram_to_kernel (E : Graph I C) (n : ℕ) (start : I → C)
    (c : Fin n → I → C) (hc : c ∈ diagrams E n start)
    (p : Fin n → I → ℝ) (hp : fits c p) :
    ∃ P, allowed E P ∧ ∀ i, hit P n i (start i) = ∏ t, p t i := by
  obtain ⟨r,hr,he,hrc⟩ := hc
  refine ⟨lift r p, ⟨?_,?_,?_⟩,?_⟩
  · intro t y i z
    unfold lift
    by_cases h : t < n
    · simp only [dite_eq_left h]
      split
      · split
        · exact hp.1 _ _
        exact le_rfl
      exact le_rfl
    simp [h]
  · intro t y
    by_cases h : t < n
    · have hh (i : I) :
          (∑ z, lift r p t y i z) = if c ⟨t,h⟩ i = y then p ⟨t,h⟩ i else 0 := by
        rw [hrc]
        by_cases hy : r i (t+1) = y <;> simp [lift,h,hy]
      simp_rw [hh]
      rw [← sum_filter]
      exact hp.2 _ _
    simp [lift,h]
  · intro t y i z hpos
    by_cases h : t < n
    · by_cases hy : r i (t+1) = y
      · by_cases hz : r i t = z
        · rw [← hy,← hz]
          exact he i t h
        simp [lift,h,hy,hz] at hpos
      simp [lift,h,hy] at hpos
    simp [lift,h] at hpos
  · intro i
    rw [← hr i, lift_hit r p i n le_rfl, Finset.prod_fin_eq_prod_range]


def guarantees (E : Graph I C) (n : ℕ) (start : I → C) : Set ℝ :=
  {s | ∃ P, allowed E P ∧ ∀ i, s ≤ hit P n i (start i)}

def risks (E : Graph I C) (n : ℕ) (start : I → C) : Set ℝ :=
  {u | ∃ P, allowed E P ∧ ∀ i, (1 - hit P n i (start i)) / 2 ≤ u}

omit [DecidableEq C] in
theorem risk_from_hit (E : Graph I C) (n : ℕ) (start : I → C) {s : ℝ}
    (hs : IsGreatest (guarantees E n start) s) :
    IsLeast (risks E n start) ((1-s)/2) := by
  obtain ⟨P,hP,hb⟩ := hs.1
  refine ⟨⟨P,hP,fun i => ?_⟩, ?_⟩
  · linarith [hb i]
  rintro r ⟨Q,hQ,hq⟩
  have hr : 1-2*r ∈ guarantees E n start := by
    refine ⟨Q,hQ,fun i => ?_⟩
    linarith [hq i]
  linarith [hs.2 hr]

theorem no_route (E : Graph I C) (n : ℕ) (start : I → C)
    (hempty : ¬ (diagrams E n start).Nonempty) :
    IsGreatest (guarantees E n start) 0 := by
  let P : Kernel I C := fun _ _ _ _ => 0
  have hP : allowed E P := by
    simp [allowed,P]
  refine ⟨⟨P,hP,fun i => ?_⟩, ?_⟩
  · cases n <;> simp [hit,P]
  rintro s ⟨Q,hQ,hq⟩
  by_contra! hs
  obtain ⟨c,hc,_⟩ := kernel_to_diagram E n start Q hQ s hs hq
  exact hempty ⟨c,hc⟩

/-- One finite causal controller, arbitrary stochastic transitions with fresh coins,
a worst-case hidden address, and visible/allowed cells fixed by the resource graph.
The minimizer ranges over deterministic route diagrams, not stochastic controllers. -/
theorem causal_duality [Nonempty I] (E : Graph I C) (n : ℕ) (start : I → C)
    (hne : (diagrams E n start).Nonempty) :
    ∃ w : (diagrams E n start) → I → ℝ,
      (∀ r, w r ∈ probSet I ∧ IsMaxOn (potential r.val) (probSet I) (w r)) ∧
      ∃ r, (∀ u, potential r.val (w r) ≤ potential u.val (w u)) ∧
        IsGreatest (guarantees E n start) (exp (-potential r.val (w r))) ∧
        IsLeast (risks E n start) ((1-exp (-potential r.val (w r)))/2) := by
  classical
  let R := ↥(diagrams E n start)
  let : Fintype R := Fintype.ofFinite R
  let : Nonempty R := hne.to_subtype
  obtain ⟨w,hw,r,hr,hval⟩ := route_family_duality (fun u : R => u.val)
  have hhit : IsGreatest (guarantees E n start) (exp (-potential r.val (w r))) := by
    obtain ⟨u,p,hp,hps⟩ := hval.1
    obtain ⟨P,hP,hmatch⟩ := diagram_to_kernel E n start u.val u.property p hp
    refine ⟨⟨P,hP,fun i => (hps i).trans_eq (hmatch i).symm⟩, ?_⟩
    rintro s ⟨Q,hQ,hq⟩
    rcases le_or_gt s 0 with h|h
    · exact h.trans (exp_pos _).le
    obtain ⟨c,hc,v,hv,hs⟩ := kernel_to_diagram E n start Q hQ s h hq
    exact hval.2 ⟨⟨c,hc⟩,v,hv,hs⟩
  exact ⟨w,hw,r,hr,hhit,risk_from_hit E n start hhit⟩

end AddressAudit
#print axioms AddressAudit.prune_path
#print axioms AddressAudit.kernel_to_diagram
#print axioms AddressAudit.lift_hit
#print axioms AddressAudit.diagram_to_kernel
#print axioms AddressAudit.risk_from_hit
#print axioms AddressAudit.no_route
#print axioms AddressAudit.causal_duality
