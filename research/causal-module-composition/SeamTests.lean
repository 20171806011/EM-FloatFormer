import SeamPrice

open Finset
open scoped Classical
noncomputable section
namespace Seam

variable {V R M D : Type} [Fintype V] [Fintype R] [Fintype M]

/-- A binary decision at a code, with fresh randomization permitted. -/
structure Decision (M : Type) where
  z : M → ℝ
  prob : ∀ m, 0 ≤ z m ∧ z m ≤ 1

/-- The two possible acts have conditional expected losses a(r) and b(r).
Use z(m) as the probability of the second act. -/
def decisionLoss (a b : R → ℝ) (r : R) (z : ℝ) := (1-z)*a r + z*b r

def testRisk (A : Plate V R D) (F : Channel R M) (a b : R → ℝ) (P : Decision M) :=
  ∑ r, ∑ m, weight A r * F.p r m * decisionLoss a b r (P.z m)

def idealRisk (A : Plate V R D) (a b : R → ℝ) :=
  ∑ r, weight A r * min (a r) (b r)

def SolvesTest (A : Plate V R D) (F : Channel R M) (a b : R → ℝ) :=
  ∃ P, testRisk A F a b P ≤ idealRisk A a b

omit [Fintype V] [Fintype R] [Fintype M] in
theorem decision_nn (a b : R → ℝ) (r : R) (z : ℝ) (h : 0 ≤ z ∧ z ≤ 1) :
    min (a r) (b r) ≤ decisionLoss a b r z := by
  unfold decisionLoss
  have u := mul_le_mul_of_nonneg_left (min_le_left (a r) (b r)) (sub_nonneg.mpr h.2)
  have v := mul_le_mul_of_nonneg_left (min_le_right (a r) (b r)) h.1
  linarith

theorem risk_gap (A : Plate V R D) (F : Channel R M) (a b : R → ℝ) (P : Decision M) :
    testRisk A F a b P - idealRisk A a b =
      ∑ r, ∑ m, weight A r * F.p r m *
        (decisionLoss a b r (P.z m) - min (a r) (b r)) := by
  simp only [mul_sub,sum_sub_distrib]
  unfold testRisk idealRisk
  congr 1
  apply sum_congr rfl
  intro r _
  rw [← sum_mul,← mul_sum,F.rows,mul_one]

theorem local_optimal {A : Plate V R D} {F : Channel R M} {a b : R → ℝ} {P : Decision M}
    (h : testRisk A F a b P ≤ idealRisk A a b)
    {r : R} {m : M} (pos : 0 < F.p r m) :
    decisionLoss a b r (P.z m) = min (a r) (b r) := by
  have nn (i j) : 0 ≤ weight A i * F.p i j *
      (decisionLoss a b i (P.z j) - min (a i) (b i)) :=
    mul_nonneg (mul_nonneg (A.live i).le (F.nn i j))
      (sub_nonneg.mpr (decision_nn a b i _ (P.prob j)))
  have z := sub_nonpos.mpr h
  rw [risk_gap] at z
  have e := (single_le_sum (fun j _ => nn r j) (mem_univ m)).trans
    ((single_le_sum (fun i _ => sum_nonneg (fun j _ => nn i j)) (mem_univ r)).trans z)
  have eq := le_antisymm e (nn r m)
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (mul_pos (A.live r) pos).ne')

theorem test_from_local {A : Plate V R D} {F : Channel R M} {a b : R → ℝ} {P : Decision M}
    (h : ∀ r m, 0 < F.p r m → decisionLoss a b r (P.z m) = min (a r) (b r)) :
    testRisk A F a b P ≤ idealRisk A a b := by
  rw [← sub_nonpos,risk_gap]
  apply le_of_eq
  refine sum_eq_zero fun r _ => sum_eq_zero fun m _ => ?_
  rcases (F.nn r m).eq_or_lt with e|e
  · simp [← e]
  rw [h r m e,sub_self,mul_zero]

theorem pure_decision {A : Plate V R D} {F : Channel R M} (pure : PureCells A F)
    (f : R → ℝ) (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1)
    (respects : ∀ r s, signature A r = signature A s → f r = f s) :
    ∃ P : Decision M, ∀ r m, 0 < F.p r m → P.z m = f r := by
  have h (m : M) : ∃ z : ℝ, (0 ≤ z ∧ z ≤ 1) ∧ (∀ r, 0 < F.p r m → z = f r) := by
    by_cases live : ∃ r, 0 < F.p r m
    · obtain ⟨r,hr⟩ := live
      exact ⟨f r,hf _,fun s hs => respects _ _ (pure r s m hr hs)⟩
    exact ⟨0,by norm_num,fun r hr => False.elim (live ⟨r,hr⟩)⟩
  choose z hz he using h
  exact ⟨⟨z,hz⟩,fun r m => he m r⟩

theorem strict_conflict {A : Plate V R D} {F : Channel R M} {a b : R → ℝ}
    (h : SolvesTest A F a b) {r s : R} {m : M} (hr : 0 < F.p r m) (hs : 0 < F.p s m)
    (lo : a r < b r) (hi : b s < a s) : False := by
  obtain ⟨P,hp⟩ := h
  have x := local_optimal hp hr
  have y := local_optimal hp hs
  rw [min_eq_left lo.le,decisionLoss] at x
  rw [min_eq_right hi.le,decisionLoss] at y
  have z : P.z m = 0 := by
    by_contra ne
    have pos := mul_pos ((P.prob m).1.lt_of_ne (Ne.symm ne)) (sub_pos.mpr lo)
    linarith
  rw [z] at y
  linarith

omit [Fintype R] in
theorem score_range (A : Plate V R D) (v : V) (r : R) :
    0 ≤ score A v r ∧ score A v r ≤ 1 := by
  exact ⟨div_nonneg (A.nn _ _) (A.live r).le,(div_le_one (A.live r)).mpr
    (single_le_sum (fun u _ => A.nn u r) (mem_univ v))⟩

/-- A hidden event v versus a constant price b. Only a binary act is required. -/
def Bet (A : Plate V R D) (F : Channel R M) (v : V) (b : ℝ) :=
  SolvesTest A F (score A v) (fun _ => b)

theorem bet_from_pure {A : Plate V R D} {F : Channel R M} (pure : PureCells A F)
    (v : V) (b : ℝ) : Bet A F v b := by
  let f := fun r => if score A v r ≤ b then (0:ℝ) else 1
  obtain ⟨P,hp⟩ := pure_decision pure f (fun _ => by unfold f; split <;> norm_num)
    (by
      intro r s eq
      have h : score A v r = score A v s := congrFun (congrArg Prod.fst eq) v
      simp [f,h])
  refine ⟨P,test_from_local ?_⟩
  intro r m hr
  rw [hp r m hr]
  unfold f decisionLoss
  split
  · rename_i le
    simp [min_eq_left le]
  · rename_i lt
    simp [min_eq_right (le_of_not_ge lt)]

def Guarded (F : Channel R M) (h : R → Prop) (P : Decision M) :=
  ∀ r m, 0 < F.p r m → h r → P.z m = 0

def SkipMass (A : Plate V R D) (F : Channel R M) (P : Decision M) :=
  ∑ r, ∑ m, weight A r * F.p r m * (1-P.z m)

/-- Twice the unnormalized error for a fair bit. The paid read reveals the bit.
A purchase is prohibited on every high record sharing the code. -/
def Buy (A : Plate V R D) (F : Channel R M) (h : R → Prop) :=
  ∃ P, Guarded F h P ∧ SkipMass A F P ≤ ∑ r, if h r then weight A r else 0

def blocked (h : R → Prop) (r : R) : ℝ := if h r then 1 else 0

theorem buy_ideal (A : Plate V R D) (h : R → Prop) :
    idealRisk A (fun _ => 1) (blocked h) = ∑ r, if h r then weight A r else 0 := by
  unfold idealRisk blocked
  apply sum_congr rfl
  intro r _
  split <;> simp

theorem buy_risk (A : Plate V R D) (F : Channel R M) (h : R → Prop)
    (P : Decision M) (g : Guarded F h P) :
    testRisk A F (fun _ => 1) (blocked h) P = SkipMass A F P := by
  unfold testRisk SkipMass
  refine sum_congr rfl fun r _ => sum_congr rfl fun m _ => ?_
  rcases (F.nn r m).eq_or_lt with e|e
  · simp [← e]
  by_cases hr : h r
  · simp [g r m e hr,decisionLoss]
  simp [decisionLoss,blocked,hr]

theorem buy_from_pure {A : Plate V R D} {F : Channel R M} (pure : PureCells A F)
    (v : V) (d : D) (t : ℕ) : Buy A F (fun r => t ≤ A.c v r d) := by
  let f := fun r => if t ≤ A.c v r d then (0:ℝ) else 1
  obtain ⟨P,hp⟩ := pure_decision pure f (fun _ => by unfold f; split <;> norm_num)
    (by
      intro r s eq
      have h : A.c v r d = A.c v s d := congrFun (congrFun (congrArg Prod.snd eq) v) d
      simp [f,h])
  have g : Guarded F (fun r => t ≤ A.c v r d) P := by
    intro r m hr high
    rw [hp r m hr]
    exact ite_eq_left high
  refine ⟨P,g,?_⟩
  rw [← buy_risk A F _ P g,← buy_ideal]
  apply test_from_local
  intro r m hr
  rw [hp r m hr]
  by_cases hi : t ≤ A.c v r d <;> simp [decisionLoss,f,blocked,hi]

theorem buy_conflict {A : Plate V R D} {F : Channel R M} {h : R → Prop}
    (ok : Buy A F h) {r s : R} {m : M} (hr : 0 < F.p r m) (hs : 0 < F.p s m)
    (lo : ¬h r) (hi : h s) : False := by
  obtain ⟨P,g,win⟩ := ok
  rw [← buy_risk A F _ P g,← buy_ideal] at win
  have hit := local_optimal win hr
  simp [decisionLoss,g s m hs hi,blocked,lo] at hit

def testCap (A : Plate V R D) (d : D) := univ.sup fun v => univ.sup fun r => A.c v r d

theorem testCap_le (A : Plate V R D) (v : V) (r : R) (d : D) :
    A.c v r d ≤ testCap A d :=
  (le_sup (f := fun t => A.c v t d) (mem_univ r)).trans
    (le_sup (f := fun u => univ.sup fun t => A.c u t d) (mem_univ v))

/-- The debit depends on the latent world u and the fixed question v.
It never accesses the old row or transmits the charge to the controller. -/
theorem priced_guard (A : Plate V R D) (v : V) (r : R) (d : D) (t : ℕ) (pos : 0 < t) :
    t ≤ A.c v r d ↔ ∃ u : V, 0 < A.k u r ∧
      testCap A d < A.c u r d + if u = v then testCap A d + 1 - t else 0 := by
  constructor
  · intro high
    have live : 0 < A.k v r := by
      rcases (A.nn v r).eq_or_lt with e|e
      · rw [A.empty v r d e.symm] at high
        omega
      exact e
    refine ⟨v,live,?_⟩
    rw [ite_eq_left rfl]
    omega
  · rintro ⟨u,_,hit⟩
    have bound := testCap_le A u r d
    split at hit
    · subst u
      omega
    omega

def Probes (A : Plate V R D) (F : Channel R M) :=
  (∀ v r s, Bet A F v ((score A v r + score A v s)/2)) ∧
  (∀ v d s, 0 < A.c v s d → Buy A F (fun r => A.c v s d ≤ A.c v r d))

theorem probe_cells (A : Plate V R D) (F : Channel R M) :
    Probes A F ↔ PureCells A F := by
  constructor
  · rintro ⟨bets,buys⟩ r s m hr hs
    have ev (a b : R) (ha : 0 < F.p a m) (hb : 0 < F.p b m) (v : V) :
        score A v b ≤ score A v a := by
      by_contra! lo
      exact strict_conflict (bets v a b) ha hb (by linarith) (by linarith)
    have co (a b : R) (ha : 0 < F.p a m) (hb : 0 < F.p b m) (v : V) (d : D) :
        A.c v b d ≤ A.c v a d := by
      by_contra! lo
      exact buy_conflict (buys v d b (by omega)) ha hb (not_le.mpr lo) le_rfl
    exact Prod.ext (funext fun v => le_antisymm (ev s r hs hr v) (ev r s hr hs v))
      (funext fun v => funext fun d =>
        le_antisymm (co s r hs hr v d) (co r s hr hs v d))
  · intro h
    exact ⟨fun v _ _ => bet_from_pure h v _,fun v d _ _ => buy_from_pure h v d _⟩

/-- Finite binary experiments suffice for exact equivalence at a live fixed cut. -/
theorem finite_test_basis {I X : Type} [Fintype I] [Fintype X]
    (A : Kernel I (X × R) D) (ok : ∀ i, A.ok i) (live : Live A) (F : Channel R M) (r : R) :
    Probes (marks A live) F ↔ EquivalentAtCut A F := by
  rw [probe_cells,free_equivalent A ok live F r]

/-- The action loss only examines the latent index u, never the old row r.
The omitted common normalization is the total mass of the plate. -/
theorem bet_risk (A : Plate V R D) (F : Channel R M) (P : Decision M) (v : V) (b : ℝ) :
    testRisk A F (score A v) (fun _ => b) P =
      ∑ r, ∑ m, F.p r m *
        ∑ u, A.k u r * ((1-P.z m) * (if v = u then 1 else 0) + P.z m * b) := by
  unfold testRisk
  refine sum_congr rfl fun r _ => sum_congr rfl fun m _ => ?_
  simp only [mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,sum_ite_eq,mem_univ,
    ite_true,← sum_mul]
  unfold decisionLoss
  rw [← disintegrate A v r]
  unfold weight
  ring

end Seam

#print axioms Seam.decision_nn
#print axioms Seam.risk_gap
#print axioms Seam.local_optimal
#print axioms Seam.test_from_local
#print axioms Seam.pure_decision
#print axioms Seam.strict_conflict
#print axioms Seam.score_range
#print axioms Seam.bet_from_pure
#print axioms Seam.buy_ideal
#print axioms Seam.buy_risk
#print axioms Seam.buy_from_pure
#print axioms Seam.buy_conflict
#print axioms Seam.testCap_le
#print axioms Seam.priced_guard
#print axioms Seam.probe_cells
#print axioms Seam.finite_test_basis
#print axioms Seam.bet_risk
