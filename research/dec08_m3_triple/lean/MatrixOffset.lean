import Cubic
import LongWedges

/-! The shared partition offset is selected on the actual Boolean incidence
matrix.  At each pair of column labels its cost is exactly the number of
common incident rows when the pair is cut. -/
namespace M3MatrixOffset
open M3NearLossless M3Cubic M3Dec08Wedges

def common (rows : List Nat) (e : Nat → Nat → Bool) (j k : Nat) : List Nat :=
  rows.filter fun i => e i j && e i k

/-- The extreme actual common rows witness the full (cardinality minus one)
product bound used in the offset theorem, including zero displacement. -/
theorem common_product (rows cols : List Nat) (e : Nat → Nat → Bool) (M j k : Nat)
    (hn : rows.Nodup) (hrect : rect rows cols e M) (hj : j ∈ cols) (hk : k ∈ cols) :
    ((common rows e j k).length-1)*gap j k ≤ M := by
  let xs := common rows e j k
  change (xs.length-1)*gap j k ≤ M
  by_cases hnil : xs = []
  · simp [hnil]
  · let lo := xs.min hnil
    let hi := xs.max hnil
    have hlow : lo ∈ xs := List.min_mem hnil
    have hhigh : hi ∈ xs := List.max_mem hnil
    have hnodup : xs.Nodup :=
      List.Sublist.nodup (List.filter_sublist (p := fun i => e i j && e i k) (l := rows)) hn
    have inside : xs ⊆ List.range' lo (hi-lo+1) := by
      intro a ha
      have hal : lo ≤ a := List.min_le_of_mem ha
      have hau : a ≤ hi := List.le_max_of_mem ha
      apply List.mem_range'.2
      exact ⟨a-lo, by omega, by simp; omega⟩
    have num : xs.length ≤ hi-lo+1 := by simpa using hnodup.length_le_of_subset inside
    have ext (a : Nat) (ha : a ∈ xs) : a ∈ rows ∧ e a j = true ∧ e a k = true := by
      obtain ⟨har,hear⟩ := List.mem_filter.mp ha
      exact ⟨har,Bool.and_eq_true_iff.mp hear⟩
    obtain ⟨hlo,elj,elk⟩ := ext lo hlow
    obtain ⟨hhi,ehj,ehk⟩ := ext hi hhigh
    have r := hrect lo hlo hi hhi j hj k hk elj ehj elk ehk
    have dist : xs.length-1 ≤ gap lo hi := by unfold gap; omega
    exact Nat.le_trans (Nat.mul_le_mul_right _ dist) r

def pairs (cols : List Nat) := cols.flatMap fun j => cols.map (fun k => (j,k))

private theorem pair_num (cols : List Nat) : (pairs cols).length = cols.length^2 := by
  have h (xs : List Nat) : (xs.flatMap (fun j => cols.map (fun k => (j,k)))).length =
      xs.length*cols.length := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.add_mul]; omega
  simpa [pairs,Nat.pow_two] using h cols

def endpoints (cols : List Nat) (i : Nat) : Nat × Nat := ((pairs cols)[i]?).getD (0,0)

private theorem labels (cols : List Nat) (i : Nat) (hi : i < (pairs cols).length) :
    (endpoints cols i).1 ∈ cols ∧ (endpoints cols i).2 ∈ cols := by
  have h : (pairs cols)[i] ∈ pairs cols := List.getElem_mem hi
  obtain ⟨j,hj,hh⟩ := List.mem_flatMap.mp h
  obtain ⟨k,hk,he⟩ := List.mem_map.mp hh
  have hp : endpoints cols i = (j,k) := by
    simp only [endpoints, List.getElem?_eq_getElem hi, Option.getD_some]
    exact he.symm
  simp [hp,hj,hk]

def cutWedges (rows cols : List Nat) (e : Nat → Nat → Bool) (b off : Nat) : Nat :=
  total (pairs cols).length fun i =>
    let p := endpoints cols i
    (if (p.1+off)/b = (p.2+off)/b then 0 else 1) * (common rows e p.1 p.2).length

/-- All ordered endpoint pairs occur in the Cartesian product of the
column list. One common offset bounds the *actual* cut ordered wedges,
starting from the four-edge rectangle hypothesis on that same matrix. -/
theorem matrix_offset (rows cols : List Nat) (e : Nat → Nat → Bool) (M b : Nat)
    (hb : 0 < b) (hn : rows.Nodup) (hr : rect rows cols e M) :
    ∃ off < b, b*cutWedges rows cols e b off ≤ cols.length^2*(b+M) := by
  let p := endpoints cols
  let w := fun i => gap (p i).1 (p i).2
  let x := fun i => min (p i).1 (p i).2
  let c := fun i => (common rows e (p i).1 (p i).2).length
  obtain ⟨off,hb',h⟩ := offset_wedges b (pairs cols).length M x w c hb
    (by intro i hi; exact common_product rows cols e M _ _ hn hr (labels cols i hi).1 (labels cols i hi).2)
  have same (i : Nat) : (x i+off)/b=(x i+off+w i)/b ↔
      ((p i).1+off)/b=((p i).2+off)/b := by
    dsimp [x,w,gap]
    by_cases hl : (p i).1 ≤ (p i).2
    · rw [Nat.min_eq_left hl]
      have eq : (p i).1+off+((p i).1-(p i).2+((p i).2-(p i).1)) = (p i).2+off := by omega
      rw [eq]
    · rw [Nat.min_eq_right (show (p i).2 ≤ (p i).1 by omega)]
      have eq : (p i).2+off+((p i).1-(p i).2+((p i).2-(p i).1)) = (p i).1+off := by omega
      rw [eq,eq_comm]
  simp only [same] at h
  refine ⟨off,hb', ?_⟩
  simpa only [cutWedges, ← pair_num] using h

#print axioms common_product
#print axioms matrix_offset
end M3MatrixOffset
