import TruthDesign
import Solver
import Mathlib.Data.Fintype.Card

/-! Absorbing failure on a finite age grid. The existing panel convention is
    true = success, so the failure indicator is the complement of a panel bit. -/
namespace M8Monotone
open M8Lifetime

def fail {S T} (x : Trace S T) (i : Fin S) (j : Fin T) : Bool := !x i j

def AgingRow {T} (row : Fin T → Bool) : Prop :=
  ∀ a b, a ≤ b → row b = true → row a = true

instance {T} (row : Fin T → Bool) : Decidable (AgingRow row) := by
  unfold AgingRow
  infer_instance

def Aging {S T} (x : Trace S T) : Prop := ∀ i, AgingRow (x i)

theorem aging_iff_absorbing {S T} (x : Trace S T) :
    Aging x ↔ ∀ i a b, a ≤ b → fail x i a = true → fail x i b = true := by
  constructor
  · intro hm i a b hab ha
    cases hb : x i b with
    | false => simp [fail, hb]
    | true => simp [fail, hm i a b hab hb] at ha
  · intro hm i a b hab hb
    cases ha : x i a with
    | true => rfl
    | false =>
      have := hm i a b hab (by simp [fail, ha])
      simp [fail, hb] at this

theorem total_antitone {S T} {x : Trace S T} (hm : Aging x) {a b : Fin T} (hab : a ≤ b) :
    total x b ≤ total x a :=
  List.countP_mono_left (fun i _ hi => hm i a b hab hi)

def countFail {S T} (x : Trace S T) (j : Fin T) := countRows (fun i => fail x i j)

theorem countFail_mono {S T} {x : Trace S T} (hm : Aging x) {a b : Fin T} (hab : a ≤ b) :
    countFail x a ≤ countFail x b :=
  List.countP_mono_left (fun i _ hi => (aging_iff_absorbing x).mp hm i a b hab hi)

theorem count_partition {S T} (x : Trace S T) (j : Fin T) :
    total x j + countFail x j = S := by
  simpa [total, countFail, countRows, fail] using
    (List.length_eq_countP_add_countP (fun i => x i j) (l := List.finRange S)).symm

/-- Endpoint tests also work at age zero, right censoring, and on the empty grid. -/
theorem endpoint_iff {S T} {x : Trace S T} (hm : Aging x) (q h : Nat) :
    LifetimeIs x q h ↔ h ≤ T ∧
      (∀ j : Fin T, j.val + 1 = h → q ≤ total x j) ∧
      (∀ j : Fin T, j.val = h → total x j < q) := by
  constructor
  · rintro ⟨bound, before, atAge⟩
    exact ⟨bound, fun j hj => before j (by omega), atAge⟩
  · rintro ⟨bound, prev, atAge⟩
    refine ⟨bound, ?_, atAge⟩
    intro j hj
    let last : Fin T := ⟨h-1, by omega⟩
    apply (prev last (by dsimp [last]; omega)).trans
    apply total_antitone hm
    change j.val ≤ h-1
    omega

/-- q counts successes in the repository; S−q+1 counts failures at crossing. -/
theorem endpoint_fail_iff {S T} {x : Trace S T} (hm : Aging x) {q h : Nat} (hq : q ≤ S) :
    lifetime x q = h ↔ h ≤ T ∧
      (∀ j : Fin T, j.val + 1 = h → countFail x j < S-q+1) ∧
      (∀ j : Fin T, j.val = h → S-q+1 ≤ countFail x j) := by
  have spec : lifetime x q = h ↔ LifetimeIs x q h :=
    ⟨fun e => e ▸ lifetime_spec x q, lifetime_unique (lifetime_spec x q)⟩
  rw [spec, endpoint_iff hm]
  constructor <;> rintro ⟨bound, pre, hit⟩ <;>
    exact ⟨bound, fun j hj => by have := count_partition x j; have := pre j hj; omega,
      fun j hj => by have := count_partition x j; have := hit j hj; omega⟩

theorem completion_aging {S T} (y : Trace S T) (B : Mask S) (h : Nat)
    (outside : ∀ i, B i = false → AgingRow (y i)) : Aging (completion y B h) := by
  intro i a b hab
  cases hi : B i with
  | false => simpa [completion, hi] using outside i hi a b hab
  | true =>
    simp only [completion, hi, ite_true, decide_eq_true_eq]
    exact fun hb => lt_of_le_of_lt hab hb

/-- Fits forces every nonmonotone proxy row into the repair mask. -/
theorem fixed_mask_iff {S T} (y : Trace S T) (B : Mask S) (q h : Nat) :
    (∃ x, Fits y x B ∧ Aging x ∧ LifetimeIs x q h) ↔
    (∀ i, B i = false → AgingRow (y i)) ∧ h ≤ T ∧
      (∀ j : Fin T, j.val + 1 = h → q ≤ upper y B j) ∧
      (∀ j : Fin T, j.val = h → lower y B j < q) := by
  constructor
  · rintro ⟨x, hf, hm, hl⟩
    obtain ⟨bound, hp, hh⟩ := (endpoint_iff hm q h).mp hl
    refine ⟨?_, bound, fun j hj => (hp j hj).trans (column_bounds hf j).2,
      fun j hj => lt_of_le_of_lt (column_bounds hf j).1 (hh j hj)⟩
    intro i hi
    rw [← show x i = y i from funext (hf i hi)]
    exact hm i
  · rintro ⟨outside, bound, hp, hh⟩
    have hm := completion_aging y B h outside
    refine ⟨completion y B h, completion_fits y B h, hm, (endpoint_iff hm q h).mpr
      ⟨bound, ?_, ?_⟩⟩
    · intro j hj
      rw [completion_before y B (by omega : j.val < h)]
      exact hp j hj
    · intro j hj
      rw [completion_at y B hj]
      exact hh j hj

def forced {S T} (y : Trace S T) : Finset (Fin S) :=
  Finset.univ.filter (fun i => ¬ AgingRow (y i))

/-- Monotone proxy rows already unsuccessful one column before the candidate. -/
def early {S T} (y : Trace S T) (h : Nat) : Finset (Fin S) :=
  Finset.univ.filter (fun i => AgingRow (y i) ∧ ∃ j : Fin T, j.val + 1 = h ∧ y i j = false)

/-- Monotone proxy rows still successful at the candidate failure column. -/
def late {S T} (y : Trace S T) (h : Nat) : Finset (Fin S) :=
  Finset.univ.filter (fun i => AgingRow (y i) ∧ ∃ j : Fin T, j.val = h ∧ y i j = true)

def repairCost {S T} (y : Trace S T) (q h : Nat) : Nat :=
  (forced y).card + ((early y h).card - (S-q)) + ((late y h).card - (q-1))

private theorem classes_disjoint {S T} (y : Trace S T) (h : Nat) :
    Disjoint (forced y) (early y h) ∧ Disjoint (forced y) (late y h) ∧
      Disjoint (early y h) (late y h) := by
  simp only [Finset.disjoint_left, forced, early, late, Finset.mem_filter, Finset.mem_univ,
    true_and]
  refine ⟨fun _ hn he => hn he.1, fun _ hn hl => hn hl.1, ?_⟩
  rintro i ⟨hm, a, ha, ba⟩ ⟨_, b, hb, bb⟩
  have hab : a ≤ b := by change a.val ≤ b.val; omega
  have pass := hm a b hab bb
  simp [ba] at pass

private def rowsOf {S} (B : Mask S) := Finset.univ.filter (fun i => B i = true)

private theorem card_rowsOf {S} (B : Mask S) : (rowsOf B).card = countRows B := by
  rw [countRows, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange S).filter B), List.toFinset_filter,
    List.toFinset_finRange]
  rfl

private theorem end_counts {S T} {y : Trace S T} {B : Mask S} {h : Nat}
    (outside : ∀ i, B i = false → AgingRow (y i)) :
    (∀ j : Fin T, j.val + 1 = h →
      (early y h \ rowsOf B).card + upper y B j = S) ∧
    (∀ j : Fin T, j.val = h → (late y h \ rowsOf B).card = lower y B j) := by
  constructor
  · intro j hj
    let p : Mask S := fun i => if B i then true else y i j
    have he : early y h \ rowsOf B = rowsOf (fun i => !p i) := by
      ext i
      cases bit : B i with
      | true => simp [early, rowsOf, p, bit]
      | false =>
        have same : ∀ a : Fin T, a.val + 1 = h ↔ a = j := fun a =>
          ⟨fun e => Fin.ext (by omega), fun e => e ▸ hj⟩
        simp [early, rowsOf, p, bit, outside i bit, same]
    rw [he, card_rowsOf]
    have parts := List.length_eq_countP_add_countP p (l := List.finRange S)
    change countRows (fun i => !p i) + countRows p = S
    simpa [countRows, Nat.add_comm] using parts.symm
  · intro j hj
    have he : late y h \ rowsOf B = rowsOf (fun i => if B i then false else y i j) := by
      ext i
      cases bit : B i with
      | true => simp [late, rowsOf, bit]
      | false =>
        have same : ∀ a : Fin T, a.val = h ↔ a = j := fun a =>
          ⟨fun e => Fin.ext (by omega), fun e => e ▸ hj⟩
        simp [late, rowsOf, bit, outside i bit, same]
    exact he ▸ card_rowsOf _

private theorem quotas {α : Type*} [DecidableEq α] (F E L : Finset α)
    (hf : Disjoint F E) (hl : Disjoint F L) (hel : Disjoint E L) (u v k : Nat) :
    (∃ R : Finset α, R.card ≤ k ∧ F ⊆ R ∧ (E \ R).card ≤ u ∧ (L \ R).card ≤ v) ↔
      F.card + (E.card-u) + (L.card-v) ≤ k := by
  constructor
  · rintro ⟨R, hr, fr, he, hh⟩
    have contained : F ∪ (E ∩ R) ∪ (L ∩ R) ⊆ R := by
      intro i hi
      simp only [Finset.mem_union, Finset.mem_inter] at hi
      rcases hi with (a | a) | a
      · exact fr a
      · exact a.2
      · exact a.2
    have sum := Finset.card_le_card contained
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨hl.mono_right Finset.inter_subset_left, hel.mono Finset.inter_subset_left
        Finset.inter_subset_left⟩),
      Finset.card_union_of_disjoint (hf.mono_right Finset.inter_subset_left)] at sum
    have first := Finset.card_sdiff_add_card_inter E R
    have second := Finset.card_sdiff_add_card_inter L R
    omega
  · intro small
    obtain ⟨a, ha, ca⟩ := Finset.exists_subset_card_eq (Nat.sub_le E.card u)
    obtain ⟨b, hb, cb⟩ := Finset.exists_subset_card_eq (Nat.sub_le L.card v)
    let R := F ∪ a ∪ b
    have fr : F ⊆ R := fun _ hi => Finset.mem_union_left _ (Finset.mem_union_left _ hi)
    have ar : a ⊆ R := fun _ hi => Finset.mem_union_left _ (Finset.mem_union_right _ hi)
    have br : b ⊆ R := fun _ hi => Finset.mem_union_right _ hi
    refine ⟨R, ?_, fr, ?_, ?_⟩
    · change (F ∪ a ∪ b).card ≤ k
      have u₁ := Finset.card_union_le F a
      have u₂ := Finset.card_union_le (F ∪ a) b
      omega
    · have le := Finset.card_le_card (Finset.sdiff_subset_sdiff_right E ar)
      rw [Finset.card_sdiff_of_subset ha, ca] at le
      omega
    · have le := Finset.card_le_card (Finset.sdiff_subset_sdiff_right L br)
      rw [Finset.card_sdiff_of_subset hb, cb] at le
      omega

def Attainable {S T} (y : Trace S T) (k q h : Nat) : Prop :=
  ∃ x, M8Audit.rowDist x y ≤ k ∧ Aging x ∧ lifetime x q = h

private theorem forced_iff {S T} (y : Trace S T) (B : Mask S) :
    forced y ⊆ rowsOf B ↔ ∀ i, B i = false → AgingRow (y i) := by
  constructor
  · intro contains i bit
    by_contra bad
    have h := contains (by simpa [forced] using bad : i ∈ forced y)
    simp [rowsOf, bit] at h
  · intro outside i hi
    have bad : ¬ AgingRow (y i) := by simpa [forced] using hi
    cases bit : B i with
    | false => exact False.elim (bad (outside i bit))
    | true => simp [rowsOf, bit]

/-- No quantification over masks or possible panels. The two threshold guards
    retain the correct answer even for q=0, q>S and empty grids/populations. -/
theorem attainable_iff_cost {S T} (y : Trace S T) (k q h : Nat) :
    Attainable y k q h ↔ h ≤ T ∧ (0 < h → q ≤ S) ∧ (h < T → 0 < q) ∧ repairCost y q h ≤ k := by
  obtain ⟨fe, fl, el⟩ := classes_disjoint y h
  have cost := quotas (forced y) (early y h) (late y h) fe fl el (S-q) (q-1) k
  constructor
  · rintro ⟨x, hd, hm, heq⟩
    obtain ⟨B, budget, fits⟩ := (M8Design.distance_iff_mask x y k).mp hd
    obtain ⟨off, bound, prev, atAge⟩ := (fixed_mask_iff y B q h).mp
      ⟨x, fits, hm, heq ▸ lifetime_spec x q⟩
    obtain ⟨ep, lp⟩ := end_counts (h := h) off
    have emax : (early y h \ rowsOf B).card ≤ S-q ∧ (0 < h → q ≤ S) := by
      by_cases pos : 0 < h
      · let j : Fin T := ⟨h-1, by omega⟩
        have hj : j.val + 1 = h := by dsimp [j]; omega
        have := ep j hj
        have := prev j hj
        omega
      · have hz : h = 0 := by omega
        simp [hz, early]
    have lmax : (late y h \ rowsOf B).card ≤ q-1 ∧ (h < T → 0 < q) := by
      by_cases lt : h < T
      · let j : Fin T := ⟨h, lt⟩
        have := lp j rfl
        have := atAge j rfl
        omega
      · have empty : late y h = ∅ := by
          ext i
          have none : ∀ j : Fin T, j.val ≠ h := fun j => by have := j.isLt; omega
          simp [late, none]
        simp [empty, lt]
    have size : (rowsOf B).card ≤ k := by rw [card_rowsOf]; exact budget
    exact ⟨bound, emax.2, lmax.2, cost.mp
      ⟨rowsOf B, size, (forced_iff y B).mpr off, emax.1, lmax.1⟩⟩
  · rintro ⟨bound, qle, qpos, small⟩
    obtain ⟨R, budget, fr, ec, lc⟩ := cost.mpr small
    let B : Mask S := fun i => decide (i ∈ R)
    have hr : rowsOf B = R := by ext i; simp [rowsOf, B]
    rw [← hr] at fr ec lc budget
    have off := (forced_iff y B).mp fr
    obtain ⟨ep, lp⟩ := end_counts (h := h) off
    obtain ⟨x, fits, hm, hl⟩ := (fixed_mask_iff y B q h).mpr (by
      refine ⟨off, bound, ?_, ?_⟩
      · intro j hj
        have := qle (by omega)
        have := ep j hj
        omega
      · intro j hj
        have := qpos (by have := j.isLt; omega)
        have := lp j hj
        omega)
    refine ⟨x, (M8Design.distance_iff_mask x y k).mpr ⟨B, ?_, fits⟩, hm,
      lifetime_unique (lifetime_spec x q) hl⟩
    change countRows B ≤ k
    rw [← card_rowsOf]
    exact budget

/-- If the proxy already ages monotonically, the ordinary sharp witness for
    every admissible mask ages monotonically as well. -/
theorem aging_proxy_unchanged {S T} {y : Trace S T} (hm : Aging y) (k q h : Nat) :
    Attainable y k q h ↔ Possible y (Budget k) q h := by
  constructor
  · rintro ⟨x, hd, _, eq⟩
    exact eq ▸ M8Design.true_horizon_possible x y k q hd
  · intro hp
    obtain ⟨B, hb, bound, pre, atAge⟩ := (sharp_lifetime y _ q h).mp hp
    obtain ⟨x, fits, mono, life⟩ := (fixed_mask_iff y B q h).mpr
      ⟨fun i _ => hm i, bound, fun j hj => pre j (by omega), atAge⟩
    exact ⟨x, (M8Design.distance_iff_mask x y k).mpr ⟨B, hb, fits⟩, mono,
      lifetime_unique (lifetime_spec x q) life⟩

def recoveringPanel : Trace 2 2 := vectorTrace #v[#v[false,true], #v[true,true]]

/-- Repairing the recovering first row exhausts the budget, so the second
    row keeps every age successful. The unrestricted model can fail at zero. -/
theorem strict_shrinkage :
    candidates recoveringPanel 1 1 = [0,2] ∧
      (∀ h, Attainable recoveringPanel 1 1 h ↔ h = 2) := by
  refine ⟨by decide, ?_⟩
  intro h
  rw [attainable_iff_cost]
  by_cases bound : h ≤ 2
  · have cases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases cases with rfl | rfl | rfl <;> decide
  · exact ⟨fun v => False.elim (bound v.1), fun e => False.elim (bound (by omega))⟩

#print axioms aging_iff_absorbing
#print axioms total_antitone
#print axioms countFail_mono
#print axioms count_partition
#print axioms endpoint_iff
#print axioms endpoint_fail_iff
#print axioms completion_aging
#print axioms fixed_mask_iff
#print axioms attainable_iff_cost
#print axioms aging_proxy_unchanged
#print axioms strict_shrinkage
end M8Monotone
