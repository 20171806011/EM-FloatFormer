import TruthDesign
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Finite-population, whole-row sampling, with or without auditor errors.
    Uniform probability is a count divided by the number of possible samples.
    Continuous-time localization uses an explicit absorbing-crossing model. -/

namespace M8Patched

open M8Lifetime M8Design M8Audit Finset

abbrev Rows (S : Nat) := Finset (Fin S)

def selected {S : Nat} (A : Rows S) : Mask S := fun i => decide (i ∈ A)

def badRows {S T : Nat} (x y : Trace S T) : Rows S :=
  univ.filter (fun i => ¬ ∀ j, x i j = y i j)

def findings {S : Nat} (A D : Rows S) : Nat := (A ∩ D).card

theorem badRows_card {S T : Nat} (x y : Trace S T) :
    (badRows x y).card = rowDist x y := by
  rw [distance_count]
  have bridge :=
    (List.nodup_finRange S).card_eq_countP (P := fun i => ¬∀ j, x i j = y i j)
  rw [List.toFinset_finRange] at bridge
  exact bridge

theorem findings_spent {S T : Nat} (A : Rows S) (x y : Trace S T) :
    findings A (badRows x y) = spent (selected A) x y := by
  let P (i : Fin S) := i ∈ A ∧ ¬∀ j, x i j = y i j
  have sets : A ∩ badRows x y = univ.filter P := by ext; simp [badRows, P]
  rw [findings, sets, ← List.toFinset_finRange,
    (List.nodup_finRange S).card_eq_countP]
  unfold spent
  generalize List.finRange S = rows
  induction rows with
  | nil => rfl
  | cons i rows ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons, ← ih]
    rw [Nat.add_comm]
    congr 1
    by_cases ha : i ∈ A
    · by_cases he : ∀ j, x i j = y i j
      · have hp : ¬P i := fun h => h.2 he
        simp [hp, selected, ha, rowCost, he]
      · have hp : P i := ⟨ha, he⟩
        simp [hp, selected, ha, rowCost, he]
    · have hp : ¬P i := fun h => ha h.1
      simp [hp, selected, ha]

def sampleSpace (S r : Nat) : Finset (Rows S) := univ.powersetCard r

theorem sample_count (S r : Nat) : (sampleSpace S r).card = S.choose r := by
  simp [sampleSpace, card_powersetCard]

def accepting {S : Nat} (D : Rows S) (r c : Nat) : Finset (Rows S) :=
  (sampleSpace S r).filter (fun A => findings A D ≤ c)

def mass (S d r b : Nat) : Nat := d.choose b * (S - d).choose (r - b)

def tailCount (S d r c : Nat) : Nat :=
  ∑ b ∈ range (min c r + 1), mass S d r b

/-- Bijection between samples with b findings and two independently chosen
    subsets of the bad and clean populations. -/
theorem fixed_findings {S : Nat} (D : Rows S) (r b : Nat) (hb : b ≤ r) :
    ((sampleSpace S r).filter (fun A => findings A D = b)).card = mass S D.card r b := by
  let pairs := (D.powersetCard b) ×ˢ ((univ \ D).powersetCard (r - b))
  have pairCount : pairs.card = mass S D.card r b := by
    simp [pairs, mass, card_product, card_powersetCard, card_sdiff_of_subset]
  rw [← pairCount]
  apply card_bij' (fun A _ => (A ∩ D, A \ D)) (fun p _ => p.1 ∪ p.2)
  · intro A ha
    obtain ⟨hr, hn⟩ := mem_filter.mp ha
    have hcard : A.card = r := (mem_powersetCard.mp hr).2
    have hdiff : (A \ D).card = r - b := by
      have split := card_sdiff_add_card_inter A D
      change (A ∩ D).card = b at hn
      omega
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, hn⟩,
      mem_powersetCard.mpr ⟨fun i hi => mem_sdiff.mpr
        ⟨mem_univ i, (mem_sdiff.mp hi).2⟩, hdiff⟩⟩
  · rintro ⟨U,V⟩ hp
    obtain ⟨u,v⟩ := mem_product.mp hp
    obtain ⟨hud,hu⟩ := mem_powersetCard.mp u
    obtain ⟨hvc,hv⟩ := mem_powersetCard.mp v
    have outside {i} (hi : i ∈ V) : i ∉ D := (mem_sdiff.mp (hvc hi)).2
    have dis : Disjoint U V := disjoint_left.mpr (fun _ hu' hv' => outside hv' (hud hu'))
    have interEq : (U ∪ V) ∩ D = U := by
      ext i
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hi,hd⟩; exact hi.elim id (fun hv' => (outside hv' hd).elim)
      · intro hi; exact ⟨Or.inl hi, hud hi⟩
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
    · rw [card_union_of_disjoint dis, hu, hv]; omega
    · simpa only [findings, interEq] using hu
  · intro A _
    exact (union_comm _ _).trans (sdiff_union_inter A D)
  · rintro ⟨U,V⟩ hp
    obtain ⟨u,v⟩ := mem_product.mp hp
    have hud := (mem_powersetCard.mp u).1
    have hvc := (mem_powersetCard.mp v).1
    have outside {i} (hi : i ∈ V) : i ∉ D := (mem_sdiff.mp (hvc hi)).2
    apply Prod.ext <;> ext i
    · by_cases h : i ∈ D
      · have hv : i ∉ V := fun hv => outside hv h
        simp [h, hv]
      · have hu : i ∉ U := fun hu => h (hud hu)
        simp [h, hu]
    · by_cases h : i ∈ D
      · have hv : i ∉ V := fun hv => outside hv h
        simp [h, hv]
      · have hu : i ∉ U := fun hu => h (hud hu)
        simp [h, hu]

theorem acceptance_count {S : Nat} (D : Rows S) (r c : Nat) :
    (accepting D r c).card = tailCount S D.card r c := by
  have maps (A : Rows S) (ha : A ∈ accepting D r c) :
      findings A D ∈ range (min c r + 1) := by
    obtain ⟨hs, hc⟩ := mem_filter.mp ha
    have hr := (mem_powersetCard.mp hs).2
    have hd : findings A D ≤ A.card := card_le_card inter_subset_left
    exact mem_range.mpr (by omega)
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro b hb
  have bound := mem_range.mp hb
  have he : ((accepting D r c).filter (fun A => findings A D = b)) =
      ((sampleSpace S r).filter (fun A => findings A D = b)) := by
    ext A
    simp only [accepting, mem_filter]
    constructor
    · rintro ⟨⟨hs, _⟩, heq⟩
      exact ⟨hs, heq⟩
    · rintro ⟨hs, heq⟩
      exact ⟨⟨hs, by omega⟩, heq⟩
  rw [he]
  exact fixed_findings D r b (by omega)

/-- Adding bad rows can only remove accepted samples, sample by sample.
    Choosing k+1 of the d bad rows gives the worst over-budget population. -/
theorem acceptance_over_budget {S : Nat} (D : Rows S) (k r c : Nat) (hd : k < D.card) :
    (accepting D r c).card ≤ tailCount S (k+1) r c := by
  obtain ⟨D',sub,card⟩ := exists_subset_card_eq (show k+1 ≤ D.card by omega)
  have mono : accepting D r c ⊆ accepting D' r c := by
    intro A hA
    obtain ⟨hr,h⟩ := mem_filter.mp hA
    exact mem_filter.mpr ⟨hr, le_trans (card_le_card (inter_subset_inter_left sub)) h⟩
  simpa [acceptance_count, card] using card_le_card mono

theorem worst_acceptance_attained (S k r c : Nat) (possible : k < S) :
    ∃ D : Rows S, D.card = k+1 ∧ (accepting D r c).card = tailCount S (k+1) r c := by
  have space : k+1 ≤ (univ : Rows S).card := by simpa using (show k+1 ≤ S by omega)
  obtain ⟨D, _, hd⟩ := exists_subset_card_eq space
  exact ⟨D, hd, by rw [acceptance_count, hd]⟩

/-- Protected patched set returned by a truthful auditor. -/
def certified {S T : Nat} (A : Rows S) (g y : Trace S T) (k q h : Nat) : Prop :=
  spent (selected A) g y ≤ k ∧ ∃ B, Budget (k - spent (selected A) g y) B ∧
    (∀ i, selected A i = true → B i = false) ∧ MaskPasses (patch (selected A) g y) B q h

theorem certificate_exact {S T : Nat} (A : Rows S) (g y : Trace S T) (k q h : Nat) :
    certified A g y k q h ↔
      ∃ x, agrees (selected A) x g ∧ rowDist x y ≤ k ∧ lifetime x q = h :=
  (audited_sharp y g (selected A) k q h).symm

open Classical in
noncomputable def omissions {S T : Nat} (x y : Trace S T) (q k r c : Nat) :
    Finset (Rows S) :=
  (accepting (badRows x y) r c).filter (fun A => ¬ certified A x y k q (lifetime x q))

theorem false_omission_count {S T : Nat} (x y : Trace S T) (q k r c : Nat) :
    (omissions x y q k r c).card ≤ tailCount S (rowDist x y) r c ∧
    (rowDist x y ≤ k → (omissions x y q k r c).card = 0) := by
  classical
  constructor
  · rw [← badRows_card, ← acceptance_count]
    exact card_le_card (filter_subset _ _)
  · intro within
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro A ha
    exact (mem_filter.mp ha).2 ((certificate_exact A x y k q _).mpr
      ⟨x, fun _ _ _ => rfl, within, rfl⟩)

theorem worst_omission_bound {S T : Nat} (x y : Trace S T) (q k r c : Nat)
    (over : k < rowDist x y) :
    (omissions x y q k r c).card ≤ tailCount S (k+1) r c := by
  classical
  exact le_trans (card_le_card (filter_subset _ _))
    (acceptance_over_budget (badRows x y) k r c (by simpa [badRows_card] using over))

/-- On a single all-pass proxy column, every failed truth bit costs one row. -/
theorem one_column_distance {S : Nat} (x : Trace S 1) :
    total x 0 + rowDist x (fun _ _ => true) = S := by
  have bits : mismatch x (fun _ _ => true) = fun i => decide (¬x i 0 = true) := by
    funext i
    have equiv : (∀ j : Fin 1, x i j = true) ↔ x i 0 = true :=
      ⟨fun h => h 0, fun h j => (congrArg (x i) (Subsingleton.elim j 0)).trans h⟩
    unfold mismatch
    exact decide_eq_decide.mpr (not_congr equiv)
  rw [distance_count, bits]
  exact (List.length_eq_countP_add_countP (fun i => x i 0) (l := List.finRange S)).symm.trans
    List.length_finRange

/-- For each over-budget bad population D the entire accepted tail can
    actually omit the truth. The single-column threshold is S-k. -/
theorem omission_bound_attained {S : Nat} (D : Rows S) (k r c : Nat) (over : k < D.card) :
    ∃ x y : Trace S 1, rowDist x y = D.card ∧
      (omissions x y (S-k) k r c).card = tailCount S D.card r c := by
  classical
  let x : Trace S 1 := fun i _ => decide (i ∉ D)
  let y : Trace S 1 := fun _ _ => true
  have bad : badRows x y = D := by ext i; simp [badRows, x, y]
  have dist : rowDist x y = D.card := by rw [← badRows_card, bad]
  have trueCount : total x 0 + rowDist x y = S := one_column_distance x
  have fail : total x 0 < S-k := by omega
  have first : lifetime x (S-k) = 0 := by
    apply lifetime_unique (lifetime_spec x (S-k))
    refine ⟨by omega, fun j hj => by omega, fun j _ => ?_⟩
    rw [Subsingleton.elim j (0 : Fin 1)]
    exact fail
  have miss (A : Rows S) : ¬certified A x y k (S-k) (lifetime x (S-k)) := by
    intro issued
    obtain ⟨z,_,within,same⟩ := (certificate_exact _ _ _ _ _ _).mp issued
    have zero : (0 : Fin 1).val = lifetime z (S-k) := (same.trans first).symm
    have atZero := (lifetime_spec z (S-k)).2.2 0 zero
    have cnt : total z 0 + rowDist z y = S := one_column_distance z
    omega
  have allAccepted : omissions x y (S-k) k r c = accepting (badRows x y) r c := by
    ext A
    simp [omissions, miss]
  exact ⟨x,y,dist, by rw [allAccepted, bad, acceptance_count]⟩

/-- Allow up to e wrong whole-row reports, even chosen adversarially after
    seeing the sample. Release the union of sharp sets obtained by trusting
    every possible subset with at most e reports discarded. -/
def robust {S T : Nat} (A : Rows S) (g y : Trace S T) (k e q h : Nat) : Prop :=
  ∃ G ⊆ A, (A \ G).card ≤ e ∧ certified G g y k q h

theorem robust_exact {S T : Nat} (A : Rows S) (g y : Trace S T) (k e q h : Nat) :
    robust A g y k e q h ↔
    ∃ x, findings A (badRows x g) ≤ e ∧ rowDist x y ≤ k ∧ lifetime x q = h := by
  constructor
  · rintro ⟨G, _, limit, hc⟩
    obtain ⟨x, agree, dist, hx⟩ := (certificate_exact _ _ _ _ _ _).mp hc
    refine ⟨x, le_trans (card_le_card ?_) limit, dist, hx⟩
    intro i hi
    obtain ⟨ha,hd⟩ := mem_inter.mp hi
    exact mem_sdiff.mpr ⟨ha, fun hg => (mem_filter.mp hd).2
      (agree i (by simp [selected, hg]))⟩
  · rintro ⟨x, limit, dist, hx⟩
    let G := A \ badRows x g
    have rem : A \ G = A ∩ badRows x g := by ext; simp [G]
    refine ⟨G, sdiff_subset, by simpa only [rem, findings] using limit,
      (certificate_exact _ _ _ _ _ _).mpr ⟨x, ?_, dist, hx⟩⟩
    intro i hi
    have hg : i ∈ G := by simpa [selected] using hi
    simpa [badRows] using (mem_sdiff.mp hg).2

theorem noisy_findings_le {S T : Nat} (A : Rows S) (x g y : Trace S T) :
    findings A (badRows x y) ≤ findings A (badRows g y) + findings A (badRows x g) := by
  apply le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  obtain ⟨ha,hn⟩ := mem_inter.mp hi
  by_cases error : ∀ j, x i j = g i j
  · apply mem_union_left
    exact mem_inter.mpr ⟨ha, mem_filter.mpr ⟨mem_univ _, fun same =>
      (mem_filter.mp hn).2 (fun j => (error j).trans (same j))⟩⟩
  · apply mem_union_right
    exact mem_inter.mpr ⟨ha, mem_filter.mpr ⟨mem_univ _, error⟩⟩

open Classical in
noncomputable def noisyOmissions {S T : Nat} (x y : Trace S T)
    (report : Rows S → Trace S T) (q k e r c : Nat) : Finset (Rows S) :=
  (sampleSpace S r).filter (fun A => findings A (badRows (report A) y) ≤ c ∧
    ¬robust A (report A) y k e q (lifetime x q))

theorem noisy_omission_bound {S T : Nat} (x y : Trace S T) (report : Rows S → Trace S T)
    (q k e r c : Nat)
    (auditor : ∀ A ∈ sampleSpace S r, findings A (badRows x (report A)) ≤ e) :
    (noisyOmissions x y report q k e r c).card ≤ tailCount S (rowDist x y) r (c+e) ∧
    (rowDist x y ≤ k → (noisyOmissions x y report q k e r c).card = 0) := by
  classical
  constructor
  · rw [← badRows_card, ← acceptance_count]
    apply card_le_card
    intro A ha
    obtain ⟨hs,acc,_⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hs, le_trans (noisy_findings_le A x (report A) y)
      (Nat.add_le_add acc (auditor A hs))⟩
  · intro within
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro A ha
    obtain ⟨hs,_,miss⟩ := mem_filter.mp ha
    exact miss ((robust_exact _ _ _ _ _ _ _).mpr ⟨x, auditor A hs, within, rfl⟩)

theorem noisy_over_budget {S T : Nat} (x y : Trace S T) (report : Rows S → Trace S T)
    (q k e r c : Nat) (over : k < rowDist x y)
    (auditor : ∀ A ∈ sampleSpace S r, findings A (badRows x (report A)) ≤ e) :
    (noisyOmissions x y report q k e r c).card ≤ tailCount S (k+1) r (c+e) := by
  apply le_trans (noisy_omission_bound x y report q k e r c auditor).1
  rw [← badRows_card, ← acceptance_count]
  exact acceptance_over_budget _ _ _ _ (by simpa [badRows_card] using over)

/-- At grid points the aggregate failure indicator is exactly the observation
    of an absorbing continuous-time threshold at τ. -/
def crossing {S T : Nat} (x : Trace S T) (q : Nat) (t : Fin T → ℝ) (τ : ℝ) : Prop :=
  ∀ j, total x j < q ↔ τ ≤ t j

/-- Exact adjacent-time bin for an interior first failure. -/
theorem intergrid_iff {S T : Nat} (x : Trace S T) (q : Nat) (t : Fin T → ℝ)
    (ordered : Monotone t) (τ : ℝ) (model : crossing x q t τ)
    (a b : Fin T) (adjacent : a.val+1 = b.val) :
    lifetime x q = b.val ↔ t a < τ ∧ τ ≤ t b := by
  constructor
  · intro h
    obtain ⟨_,before,atFailure⟩ := lifetime_spec x q
    exact ⟨lt_of_not_ge (fun he => Nat.not_lt_of_ge (before a (by omega)) ((model a).mpr he)),
      (model b).mp (atFailure b h.symm)⟩
  · rintro ⟨left,right⟩
    apply lifetime_unique (lifetime_spec x q)
    refine ⟨by omega, ?_, ?_⟩
    · intro j hj
      apply Nat.le_of_not_gt
      intro fail
      have h : j ≤ a := Fin.le_def.mpr (by omega)
      exact (not_lt_of_ge (le_trans (model j |>.mp fail) (ordered h))) left
    · intro j hj
      have same : j = b := Fin.ext hj
      simpa [same] using (model b).mpr right

/-- Every point of the interior time bin produces exactly the same full
    record when the grid labels pass up to b and fail from b onward. -/
theorem crossing_bin {S T : Nat} (x : Trace S T) (q : Nat) (t : Fin T → ℝ)
    (ordered : Monotone t) (a b : Fin T) (adjacent : a.val+1 = b.val)
    (labels : ∀ j, total x j < q ↔ b ≤ j) (τ : ℝ) :
    crossing x q t τ ↔ t a < τ ∧ τ ≤ t b := by
  constructor
  · intro model
    refine ⟨lt_of_not_ge (fun h => ?_), (model b).mp ((labels b).mpr le_rfl)⟩
    have hba : b.val ≤ a.val := (labels a).mp ((model a).mpr h)
    omega
  · rintro ⟨lo,hi⟩ j
    rw [labels j]
    constructor
    · intro h; exact hi.trans (ordered h)
    · intro seen
      by_contra! hj
      have haj : j ≤ a := Fin.le_def.mpr (by change j.val < b.val at hj; omega)
      exact (not_lt_of_ge (seen.trans (ordered haj))) lo

/-- Upper and matching endpoint lower bound for closed-interval uncertainty.
    Reports and timestamps are real, so nothing is rounded to grid indices. -/
theorem interval_minimax (l u : ℝ) (ord : l ≤ u) :
    (∀ τ, l ≤ τ → τ ≤ u → |(l+u)/2 - τ| ≤ (u-l)/2) ∧
    (∀ report : ℝ, ∃ τ, (τ = l ∨ τ = u) ∧ (u-l)/2 ≤ |report-τ|) := by
  constructor
  · intro τ lo hi
    rw [abs_le]
    constructor <;> linarith
  · intro z
    by_cases hz : z ≤ (l+u)/2
    · refine ⟨u, Or.inr rfl, ?_⟩
      rw [abs_of_nonpos (show z-u ≤ 0 by linarith)]
      linarith
    · refine ⟨l, Or.inl rfl, ?_⟩
      rw [abs_of_nonneg (show 0 ≤ z-l by linarith)]
      linarith

/-- The same radius is necessary even when the preceding passing timestamp
    itself is excluded, as in the physical crossing model above. -/
theorem halfopen_minimax (l u : ℝ) (ord : l < u) :
    (∀ τ, l < τ → τ ≤ u → |(l+u)/2 - τ| ≤ (u-l)/2) ∧
    (∀ z R : ℝ, (∀ τ, l < τ → τ ≤ u → |z-τ| ≤ R) → (u-l)/2 ≤ R) := by
  refine ⟨fun τ hlo hhi => (interval_minimax l u ord.le).1 τ hlo.le hhi, ?_⟩
  intro z R bound
  have up := (abs_le.mp (bound u ord le_rfl)).1
  by_contra! small
  have pos : l < z - R := by linarith
  let v := min u (z-R)
  have lv : l < v := lt_min ord pos
  have vu : v ≤ u := min_le_left _ _
  have vz : v ≤ z-R := min_le_right _ _
  have mid := (abs_le.mp (bound ((l+v)/2) (by linarith) (by linarith))).2
  linarith

#print axioms badRows_card
#print axioms findings_spent
#print axioms sample_count
#print axioms fixed_findings
#print axioms acceptance_count
#print axioms acceptance_over_budget
#print axioms worst_acceptance_attained
#print axioms certificate_exact
#print axioms false_omission_count
#print axioms worst_omission_bound
#print axioms one_column_distance
#print axioms omission_bound_attained
#print axioms robust_exact
#print axioms noisy_findings_le
#print axioms noisy_omission_bound
#print axioms noisy_over_budget
#print axioms intergrid_iff
#print axioms crossing_bin
#print axioms interval_minimax
#print axioms halfopen_minimax

end M8Patched
