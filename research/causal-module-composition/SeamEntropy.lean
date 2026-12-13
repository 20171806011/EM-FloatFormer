import SeamShort
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Finset
open scoped Classical
noncomputable section
namespace Seam


variable {M V : Type} [Fintype M]

/-- Natural logarithms. Divide all costs by log 2 to express them in bits. -/
def entropy (p : M → ℝ) := ∑ m, -(p m) * Real.log (p m)
def binaryCost (q : ℝ) := -q * Real.log q - (1-q)*Real.log (1-q)

theorem tangent_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    -a * Real.log a ≤ -a * Real.log b + b - a := by
  have g := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at g
  have h := mul_le_mul_of_nonneg_left g ha.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ ha.ne',mul_one] at h
  linarith

theorem binary_monotone {r q : ℝ} (half : 1 / 2 ≤ r) (le : r ≤ q) (lt : q < 1) :
    binaryCost q ≤ binaryCost r := by
  have hp : 0 < r := by linarith
  have hn : 0 < 1-r := by linarith
  have hl := Real.log_le_log hn (show 1-r ≤ r by linarith)
  have rise := mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr hl)
  have a := tangent_log (hp.trans_le le) hp
  have b := tangent_log (sub_pos.mpr lt) hn
  unfold binaryCost
  linarith

theorem binary_max {q : ℝ} (half : 1 / 2 ≤ q) (lt : q < 1) :
    binaryCost q ≤ -Real.log (1/2) := by
  have h := binary_monotone le_rfl half lt
  have he : binaryCost (1/2) = -Real.log (1/2) := by
    unfold binaryCost
    rw [show (1 : ℝ)-1/2 = 1/2 by norm_num]
    ring
  exact h.trans he.le

theorem point_entropy {p u : ℝ} (hp : 0 ≤ p) (hu : p ≤ u) :
    -p * Real.log u ≤ -p * Real.log p := by
  rcases hp.eq_or_lt with h|h
  · simp [← h]
  · exact mul_le_mul_of_nonpos_left (Real.log_le_log h hu) (neg_nonpos.mpr h.le)

theorem atom_floor (F : Channel V M) (v : V) (m : M) (high : ∀ z, F.p v z ≤ F.p v m) :
    -Real.log (F.p v m) ≤ entropy (F.p v) := by
  have h := sum_le_sum (s := univ) (fun z _ => point_entropy (F.nn v z) (high z))
  rw [← sum_mul,sum_neg_distrib,F.rows,neg_one_mul] at h
  exact h

theorem other_mass (F : Channel V M) (v : V) (m : M) :
    ∑ z ∈ univ.erase m, F.p v z = 1-F.p v m := by
  have h := sum_erase_add univ (F.p v) (mem_univ m)
  rw [F.rows] at h
  linarith

theorem split_entropy (F : Channel V M) (v : V) (m : M) :
    binaryCost (F.p v m) ≤ entropy (F.p v) := by
  have hh (z) (hz : z ∈ univ.erase m) : F.p v z ≤ 1-F.p v m := by
    rw [← other_mass]
    exact single_le_sum (fun x _ => F.nn v x) hz
  have h := sum_le_sum (s := univ.erase m) (fun z hz => point_entropy (F.nn v z) (hh z hz))
  rw [← sum_mul,sum_neg_distrib,other_mass] at h
  unfold binaryCost entropy
  rw [← sum_erase_add _ _ (mem_univ m)]
  linarith

theorem split_entropy_eq (F : Channel V M) (v : V) (m : M)
    (eq : entropy (F.p v) ≤ binaryCost (F.p v m)) :
    ∀ z, z ≠ m → 0 < F.p v z → F.p v z = 1-F.p v m := by
  intro z ne hz
  have h₀ (x) (h : x ∈ univ.erase m) : F.p v x ≤ 1-F.p v m := by
    rw [← other_mass]
    exact single_le_sum (fun a _ => F.nn v a) h
  have inZ := mem_erase.mpr ⟨ne,mem_univ z⟩
  apply le_antisymm (h₀ z inZ)
  by_contra! lt
  have h₁ := mul_lt_mul_of_neg_left (Real.log_lt_log hz lt) (neg_neg_of_pos hz)
  have h := sum_lt_sum (s := univ.erase m)
    (fun x h => point_entropy (F.nn v x) (h₀ x h)) ⟨z,inZ,h₁⟩
  rw [← sum_mul,sum_neg_distrib,other_mass] at h
  unfold binaryCost entropy at eq
  rw [← sum_erase_add _ _ (mem_univ m)] at eq
  linarith

theorem low_entropy_atom {q : ℝ} (half : 1/2 ≤ q) (lt : q < 1)
    (F : Channel V M) (v : V) (m : M) (high : ∀ z, F.p v z ≤ F.p v m)
    (h : entropy (F.p v) ≤ binaryCost q) : 1/2 ≤ F.p v m := by
  obtain ⟨z,hz⟩ := channel_some F v
  have hm := hz.trans_le (high z)
  by_contra! e
  have w := Real.log_lt_log hm e
  linarith [atom_floor F v m high,binary_max half lt]

theorem entropy_one {q : ℝ} (half : 1/2 ≤ q) (lt : q < 1) (F : Channel V M)
    (h : ∀ v, entropy (F.p v) < binaryCost q) : Short F q 1 := by
  intro v
  obtain ⟨z,_⟩ := channel_some F v
  obtain ⟨m,_,high⟩ := exists_max_image univ (F.p v) ⟨z,mem_univ z⟩
  have hm := low_entropy_atom half lt F v m (fun a => high a (mem_univ a)) (h v).le
  have big : q < F.p v m := by
    by_contra! e
    exact not_lt.mpr ((binary_monotone hm e lt).trans (split_entropy F v m)) (h v)
  exact ⟨{m},singleton_subset_iff.mpr ((names_mem _ _ _).mpr (by linarith)),
    by simp, by simpa only [sum_singleton] using big⟩

theorem entropy_two {q : ℝ} (half : 1/2 ≤ q) (lt : q < 1) (F : Channel V M)
    (h : ∀ v, entropy (F.p v) ≤ binaryCost q) : Short F q 2 := by
  intro v
  obtain ⟨z,_⟩ := channel_some F v
  obtain ⟨m,_,high⟩ := exists_max_image univ (F.p v) ⟨z,mem_univ z⟩
  have hm := low_entropy_atom half lt F v m (fun a => high a (mem_univ a)) (h v)
  have mem : m ∈ names F v := (names_mem _ _ _).mpr (by linarith)
  by_cases big : q < F.p v m
  · exact ⟨{m},singleton_subset_iff.mpr mem, by simp, by simpa only [sum_singleton] using big⟩
  have le := le_of_not_gt big
  have mass : 0 < ∑ x ∈ univ.erase m, F.p v x := by rw [other_mass];linarith
  obtain ⟨x,hx,hp⟩ := (sum_pos_iff_of_nonneg (fun x _ => F.nn v x)).mp mass
  have eq := split_entropy_eq F v m ((h v).trans (binary_monotone hm le lt))
    x (mem_erase.mp hx).1 hp
  have ne := (mem_erase.mp hx).1
  refine ⟨{x,m},insert_subset ((names_mem _ _ _).mpr hp) (singleton_subset_iff.mpr mem),
    by simp [ne],?_⟩
  rw [sum_insert (by simpa using ne),sum_singleton,eq]
  linarith

theorem entropy_ceiling [Fintype V] {q : ℝ} (half : 1/2 ≤ q) (lt : q < 1)
    (F : Channel V M) (win : Separating F q) :
    ((∀ v, entropy (F.p v) < binaryCost q) → Fintype.card V ≤ Fintype.card M) ∧
    ((∀ v, entropy (F.p v) ≤ binaryCost q) →
      Fintype.card V ≤ max (Fintype.card M) ((Fintype.card M).choose 2)) :=
  ⟨fun h => one_card (by linarith) win (entropy_one half lt F h),
   fun h => two_card (by linarith) win (entropy_two half lt F h)⟩

def pairAlphabet (M : Type) [Fintype M] : Finset (Finset M) := powersetCard 2 univ

theorem pair_letters (M : Type) [Fintype M] :
    Fintype.card (pairAlphabet M) = (Fintype.card M).choose 2 := by
  rw [Fintype.card_coe,pairAlphabet,card_powersetCard,card_univ]

theorem orient (s : pairAlphabet M) : ∃ x y, x ≠ y ∧ s.val = {x,y} :=
  card_eq_two.mp (mem_powersetCard.mp s.property).2

def leftName (s : pairAlphabet M) : M := Classical.choose (orient s)

def rightName (s : pairAlphabet M) : M := Classical.choose (Classical.choose_spec (orient s))

theorem orientation (s : pairAlphabet M) :
    leftName s ≠ rightName s ∧ s.val = {leftName s,rightName s} :=
  Classical.choose_spec (Classical.choose_spec (orient s))

def biasedPairs (M : Type) [Fintype M] (q : ℝ) (half : 1/2 ≤ q) (lt : q < 1) :
    Channel (pairAlphabet M) M where
  p v m := (if m = leftName v then q else 0) + (if m = rightName v then 1-q else 0)
  nn v m := by split <;> split <;> linarith
  rows v := by simp [sum_add_distrib]

theorem pair_support {q : ℝ} (half : 1/2 ≤ q) (lt : q < 1) (v : pairAlphabet M) :
    names (biasedPairs M q half lt) v = v.val := by
  ext m
  rw [names_mem,(orientation v).2,mem_insert,mem_singleton]
  have h₀ : 0 < q := by linarith
  have h₁ : 0 < 1-q := by linarith
  by_cases a : m = leftName v
  · subst m
    simp [biasedPairs,(orientation v).1,h₀]
  · by_cases b : m = rightName v
    · subst m
      simp only [biasedPairs,ite_eq_right a,ite_true,zero_add,or_true]
      exact iff_true_intro h₁
    · simp [biasedPairs,a,b]

theorem biased_cost {q : ℝ} (half : 1/2 ≤ q) (lt : q < 1) (v : pairAlphabet M) :
    entropy ((biasedPairs M q half lt).p v) = binaryCost q := by
  let F := biasedPairs M q half lt
  have e : entropy (F.p v) = ∑ m ∈ v.val, -F.p v m * Real.log (F.p v m) := by
    symm
    apply sum_subset (subset_univ _)
    intro m _ h
    rw [← pair_support half lt] at h
    have hz : F.p v m = 0 := le_antisymm
      (le_of_not_gt ((names_mem _ _ _).not.mp h)) (F.nn _ _)
    simp [hz]
  change entropy (F.p v) = _
  rw [e,(orientation v).2,sum_insert (by simpa using (orientation v).1),sum_singleton]
  simp [F,biasedPairs,(orientation v).1,Ne.symm (orientation v).1,binaryCost]
  ring

theorem biased_wins {q : ℝ} (half : 1/2 ≤ q) (lt : q < 1) :
    Separating (biasedPairs M q half lt) q := by
  intro a b h
  have missing : leftName a ∉ b.val ∨ rightName a ∉ b.val := by
    by_contra! bad
    have sub : a.val ⊆ b.val := by
      rw [(orientation a).2]
      exact insert_subset bad.1 (singleton_subset_iff.mpr bad.2)
    have ha := (mem_powersetCard.mp a.property).2
    have hb := (mem_powersetCard.mp b.property).2
    exact h (Subtype.ext (eq_of_subset_of_card_le sub (by omega)))
  rw [exposure_names,pair_support]
  simp only [biasedPairs,sum_add_distrib,sum_ite_eq']
  rcases missing with g|g
  · rw [ite_eq_right g]
    split <;> linarith
  · rw [ite_eq_right g]
    split <;> linarith

theorem deterministic_separates {q : ℝ} (hq : 0 ≤ q) :
    Separating (deterministic (id : M → M)) q := by
  intro a b ne
  have e : exposure (deterministic (id : M → M)) a b = 0 := by
    unfold exposure
    apply sum_eq_zero
    intro m _
    split
    · have e := (deterministic_pos _ _ _).mp ‹_›
      change b = m at e
      subst m
      simp [deterministic,ne]
    · rfl
  exact e.le.trans hq

theorem deterministic_cost (m : M) :
    entropy ((deterministic (id : M → M)).p m) = 0 := by
  unfold entropy
  apply sum_eq_zero
  intro a _
  by_cases h : m = a <;> simp [deterministic,h]

end Seam

#print axioms Seam.tangent_log
#print axioms Seam.binary_monotone
#print axioms Seam.binary_max
#print axioms Seam.point_entropy
#print axioms Seam.atom_floor
#print axioms Seam.other_mass
#print axioms Seam.split_entropy
#print axioms Seam.split_entropy_eq
#print axioms Seam.low_entropy_atom
#print axioms Seam.entropy_one
#print axioms Seam.entropy_two
#print axioms Seam.entropy_ceiling
#print axioms Seam.pair_letters
#print axioms Seam.orient
#print axioms Seam.orientation
#print axioms Seam.pair_support
#print axioms Seam.biased_cost
#print axioms Seam.biased_wins
#print axioms Seam.deterministic_separates
#print axioms Seam.deterministic_cost
