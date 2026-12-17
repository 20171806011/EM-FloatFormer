import Std

namespace EvidenceUpdate

def oldSum (ps : List (Nat × Nat)) : Nat := (ps.map Prod.fst).sum
def newSum (ps : List (Nat × Nat)) : Nat := (ps.map Prod.snd).sum

theorem sum_mono_pairs (ps : List (Nat × Nat))
    (h : ∀ p ∈ ps, p.1 ≤ p.2) : oldSum ps ≤ newSum ps := by
  induction ps with
  | nil => simp [oldSum, newSum]
  | cons p ps ih =>
    have hp := h p (by simp)
    have ht := ih (by intro q hq; exact h q (by simp [hq]))
    simp only [oldSum, newSum, List.map_cons, List.sum_cons] at ht ⊢
    omega

theorem equal_of_equal_sum_up (ps : List (Nat × Nat))
    (h : ∀ p ∈ ps, p.1 ≤ p.2) (hs : oldSum ps = newSum ps) :
    ∀ p ∈ ps, p.1 = p.2 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp := h p (by simp)
    have ht : ∀ q ∈ ps, q.1 ≤ q.2 := by
      intro q hq
      exact h q (by simp [hq])
    have hm := sum_mono_pairs ps ht
    simp only [oldSum, newSum, List.map_cons, List.sum_cons] at hs
    unfold oldSum newSum at hm
    have hp' : p.1 = p.2 := by omega
    have hs' : oldSum ps = newSum ps := by
      unfold oldSum newSum
      omega
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp'
    · exact ih ht hs' q hq

theorem equal_of_equal_sum_down (ps : List (Nat × Nat))
    (h : ∀ p ∈ ps, p.2 ≤ p.1) (hs : oldSum ps = newSum ps) :
    ∀ p ∈ ps, p.1 = p.2 := by
  let qs := ps.map fun p => (p.2, p.1)
  have hq : ∀ q ∈ qs, q.1 ≤ q.2 := by
    intro q hmem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
    exact h p hp
  have hsum : oldSum qs = newSum qs := by
    simpa [qs, oldSum, newSum, List.map_map, Function.comp_def] using hs.symm
  intro p hp
  exact (equal_of_equal_sum_up qs hq hsum (p.2, p.1) (List.mem_map.mpr ⟨p, hp, rfl⟩)).symm

theorem same_truth_sum_forces_unchanged (ps : List (Nat × Nat)) (target : Nat)
    (h : (∀ p ∈ ps, p.1 ≤ p.2) ∨ (∀ p ∈ ps, p.2 ≤ p.1))
    (oldCorrectNecessary : oldSum ps = target)
    (newCorrectNecessary : newSum ps = target) : ∀ p ∈ ps, p.1 = p.2 := by
  have hs := oldCorrectNecessary.trans newCorrectNecessary.symm
  rcases h with hu | hd
  · exact equal_of_equal_sum_up ps hu hs
  · exact equal_of_equal_sum_down ps hd hs

def level (t₀ t₁ x : Nat) : Nat := if x < t₀ then 0 else if x < t₁ then 1 else 2

theorem level_mono (t₀ t₁ x y : Nat) (h : x ≤ y) :
    level t₀ t₁ x ≤ level t₀ t₁ y := by
  unfold level
  repeat first | omega | split

theorem interval_stability (t₀ t₁ lo hi before : Nat)
    (h : lo ≤ hi) :
    (∀ x, lo ≤ x → x ≤ hi → level t₀ t₁ x = before) ↔
    (level t₀ t₁ lo = before ∧ level t₀ t₁ hi = before) := by
  constructor
  · intro hall
    exact ⟨hall lo (by omega) h, hall hi h (by omega)⟩
  · rintro ⟨ha, hb⟩ x hax hxb
    have hu := level_mono t₀ t₁ lo x hax
    have hd := level_mono t₀ t₁ x hi hxb
    omega

def agree (x y : List Nat) : Nat :=
  ((x.zip y).filter fun p => p.1 == p.2).length
def histogram (xs : List Nat) : List Nat := [0,1,2].map fun n => (xs.filter (· == n)).length

-- Frozen replay witness. These score implications are checked on the literal
-- vectors; the derivation of the vectors from the CSI data is a separate test.
theorem packet96_witness :
    let a := [1,1,0,2,0,0]
    let b := [0,0,0,0,0,0]
    let y := [0,0,2,0,1,1]
    agree a y = 0 ∧ agree b y = 3 ∧
    histogram a = histogram y ∧ histogram b ≠ histogram y := by decide

-- Any integer harm count in the sharp marginal interval constructs a table.
theorem sharp_harm_count (n a b h : Nat) (ha : a ≤ n) (hb : b ≤ n) :
    (∃ ww help rr : Nat, ww + help + h + rr = n ∧ h + rr = a ∧ help + rr = b)
      ↔ a - b ≤ h ∧ h ≤ min a (n - b) := by
  constructor
  · rintro ⟨ww, help, rr, hsum, hold, hnew⟩
    constructor
    · omega
    · exact Nat.le_min.mpr ⟨by omega, by omega⟩
  · intro hh
    have h1 := Nat.le_trans hh.2 (Nat.min_le_left a (n - b))
    have h2 := Nat.le_trans hh.2 (Nat.min_le_right a (n - b))
    exact ⟨n - b - h, b - (a - h), a - h, by omega, by omega, by omega⟩

#print axioms sum_mono_pairs
#print axioms equal_of_equal_sum_up
#print axioms equal_of_equal_sum_down
#print axioms same_truth_sum_forces_unchanged
#print axioms level_mono
#print axioms interval_stability
#print axioms packet96_witness
#print axioms sharp_harm_count

end EvidenceUpdate
