import TruthDesign
import Mathlib.Data.Fintype.Card

/-! Uniform nonadaptive audits for a row-Hamming ball.
The budget and success threshold are written b+1 and n+1. -/
namespace M8General

open M8Lifetime M8Design
open Finset

variable {S T : Nat}

def rows (p : Mask S) : Finset (Fin S) := univ.filter (fun i => p i = true)

private theorem count_rows (p : Mask S) : (rows p).card = countRows p := by
  simpa [rows, countRows] using
    (List.nodup_finRange S).card_eq_countP (P := fun i => p i = true)

def votes (x : Trace S T) (j : Fin T) : Finset (Fin S) := rows (fun i => x i j)

private theorem card_votes (x : Trace S T) (j : Fin T) : (votes x j).card = total x j :=
  count_rows _

private theorem mem_votes (x : Trace S T) (j : Fin T) (r : Fin S) :
    r ∈ votes x j ↔ x r j = true := by simp [votes, rows]

/-- The proxy success count in column j after removing the candidate row i. -/
def others (x : Trace S T) (j : Fin T) (i : Fin S) := (votes x j).erase i

private theorem total_split (x : Trace S T) (j : Fin T) (i : Fin S) :
    total x j = (others x j i).card + (if x i j then 1 else 0) := by
  rw [← card_votes]
  by_cases bit : x i j = true
  · have h := Finset.card_erase_add_one ((mem_votes _ _ _).mpr bit)
    simpa [others, bit] using h.symm
  · have h : i ∉ votes x j := fun hi => bit ((mem_votes _ _ _).mp hi)
    simp [others, erase_eq_of_notMem h, bit]

/-- All columns through the first proxy failure, inclusive when it is observed. -/
def Margin (y : Trace S T) (b n : Nat) (i : Fin S) : Prop :=
  n + 1 ≤ S ∧ ∃ j : Fin T, j.val ≤ lifetime y (n+1) ∧
    (others y j i).card ≤ n + b ∧ n ≤ (others y j i).card + b

private theorem cost_card (x y : Trace S T) :
    (rows (mismatch x y)).card = M8Audit.rowDist x y :=
  (count_rows _).trans (distance_count x y).symm

private theorem outside_cost {x y : Trace S T} {D : Finset (Fin S)}
    (fit : ∀ i, i ∉ D → x i = y i) : M8Audit.rowDist x y ≤ D.card := by
  rw [← cost_card]
  apply card_le_card
  intro i hi
  by_contra h
  have eq := fit i h
  simp [rows, mismatch, eq] at hi

private theorem others_bound {x y : Trace S T} {D : Finset (Fin S)}
    (fit : ∀ r, r ∉ D → x r = y r) (j : Fin T) (i : Fin S) :
    (others x j i).card ≤ (others y j i).card + (D.erase i).card := by
  apply le_trans (card_le_card (t := others y j i ∪ D.erase i) ?_) (card_union_le ..)
  intro r hr
  obtain ⟨hne, yes⟩ := mem_erase.mp hr
  by_cases hd : r ∈ D
  · exact mem_union_right _ (mem_erase.mpr ⟨hne, hd⟩)
  · apply mem_union_left _ (mem_erase.mpr ⟨hne, ?_⟩)
    simpa only [mem_votes, ← fit r hd] using yes

/-- Any lifetime-changing edge in a common admissible mask has a margin row. -/
private theorem edge_margin {x z y : Trace S T} {i : Fin S} {D : Finset (Fin S)}
    {b n : Nat} (inside : i ∈ D) (budget : D.card ≤ b+1)
    (xf : ∀ r, r ∉ D → x r = y r) (zf : ∀ r, r ∉ D → z r = y r)
    (edge : ∀ r, r ≠ i → x r = z r) (lt : lifetime x (n+1) < lifetime z (n+1)) :
    Margin y b n i := by
  obtain ⟨_, _, xfail⟩ := lifetime_spec x (n+1)
  obtain ⟨zb, zpre, _⟩ := lifetime_spec z (n+1)
  obtain ⟨_, _, yfail⟩ := lifetime_spec y (n+1)
  let j : Fin T := ⟨min (lifetime x (n+1)) (lifetime y (n+1)), by omega⟩
  have jdef : j.val = min (lifetime x (n+1)) (lifetime y (n+1)) := rfl
  have zp := zpre j (by omega)
  have zcap : total z j ≤ S := by
    rw [← card_votes]; exact (votes z j).card_le_univ.trans_eq (by simp)
  refine ⟨by omega, j, by omega, ?_⟩
  have ds := card_erase_add_one inside
  have up := others_bound zf j i
  have down := others_bound (x := y) (y := x) (fun r hr => (xf r hr).symm) j i
  have zs := total_split z j i
  have xs := total_split x j i
  have ys := total_split y j i
  have eq : others x j i = others z j i := by
    ext r
    by_cases h : r = i
    · simp [others, h]
    · simp [others, h, mem_votes, edge r h]
  rw [eq] at xs down
  by_cases h : lifetime x (n+1) ≤ lifetime y (n+1)
  · have fail := xfail j (by omega)
    split at zs <;> split at xs <;> omega
  · have fail := yfail j (by omega)
    split at zs <;> split at ys <;> omega

private theorem margin_hits_edges {y : Trace S T} {b n : Nat} {A : Mask S}
    (hits : ∀ i, Margin y b n i → A i = true)
    {x z : Trace S T} {i : Fin S} {D : Finset (Fin S)}
    (hi : i ∈ D) (ha : A i = false) (budget : D.card ≤ b+1)
    (xf : ∀ r, r ∉ D → x r = y r) (zf : ∀ r, r ∉ D → z r = y r)
    (edge : ∀ r, r ≠ i → x r = z r) : lifetime x (n+1) = lifetime z (n+1) := by
  by_contra ne
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · have := hits i (edge_margin hi budget xf zf edge h)
    simp_all
  · have := hits i (edge_margin hi budget zf xf (fun r hr => (edge r hr).symm) h)
    simp_all

private theorem to_patch {y : Trace S T} {b n : Nat} {A : Mask S}
    (hits : ∀ i, Margin y b n i → A i = true)
    (x : Trace S T) (valid : M8Audit.rowDist x y ≤ b+1) :
    lifetime (M8Audit.patch A x y) (n+1) = lifetime x (n+1) := by
  let D := rows (mismatch x y)
  have budget : D.card ≤ b+1 := (cost_card x y) ▸ valid
  have xf (r : Fin S) (hr : r ∉ D) : x r = y r := by
    apply funext
    simpa [D, rows, mismatch] using hr
  let restore (U : Finset (Fin S)) : Trace S T := fun r => if r ∈ U then y r else x r
  have walk (U : Finset (Fin S)) (sub : U ⊆ D) (free : ∀ i ∈ U, A i = false) :
      lifetime (restore U) (n+1) = lifetime x (n+1) := by
    induction U using Finset.induction_on with
    | empty => simp [restore]
    | @insert i U hu ih =>
      have tail : U ⊆ insert i U := subset_insert ..
      apply Eq.trans _ (ih (tail.trans sub) (fun r hr => free r (tail hr)))
      apply margin_hits_edges hits (sub (mem_insert_self ..)) (free i (mem_insert_self ..)) budget
      · intro r hr; simp [restore, xf r hr]
      · intro r hr; simp [restore, xf r hr]
      · intro r hr; simp [restore, hr]
  let U := D.filter (fun i => A i = false)
  have eq : M8Audit.patch A x y = restore U := by
    funext r
    by_cases hd : r ∈ D
    · cases ha : A r <;> simp [M8Audit.patch, restore, U, ha, hd]
    · simp [M8Audit.patch, restore, U, hd, xf r hd]
  rw [eq]
  exact walk U (filter_subset ..) (fun _ h => (mem_filter.mp h).2)

/-- Match an arbitrary target cardinality by adding or removing exactly the
necessary votes among the rows other than i. E covers all changed votes. -/
private theorem adjust {V U : Finset (Fin S)} {n b : Nat} (sub : V ⊆ U)
    (cap : n ≤ U.card) (lo : V.card ≤ n+b) (hi : n ≤ V.card+b) :
    ∃ W E : Finset (Fin S), W ⊆ U ∧ W.card = n ∧ E.card ≤ b ∧ E ⊆ U ∧
      ∀ r, r ∉ E → (r ∈ W ↔ r ∈ V) := by
  by_cases h : n ≤ V.card
  · obtain ⟨W, wv, wc⟩ := exists_subset_card_eq h
    refine ⟨W, V \ W, wv.trans sub, wc, ?_, sdiff_subset.trans sub, ?_⟩
    · rw [card_sdiff_of_subset wv, wc]; omega
    · intro r hr; simp only [mem_sdiff, not_and, not_not] at hr
      exact ⟨fun hh => wv hh, hr⟩
  · obtain ⟨W, vw, wu, wc⟩ := exists_subsuperset_card_eq sub (by omega : V.card ≤ n) cap
    refine ⟨W, W \ V, wu, wc, ?_, sdiff_subset.trans wu, ?_⟩
    · rw [card_sdiff_of_subset vw, wc]; omega
    · intro r hr; simp only [mem_sdiff, not_and, not_not] at hr
      exact ⟨hr, fun hh => vw hh⟩

private theorem margin_witness {y : Trace S T} {i : Fin S} {n b : Nat}
    (margin : Margin y b n i) :
    ∃ x z, M8Audit.rowDist x y ≤ b+1 ∧ M8Audit.rowDist z y ≤ b+1 ∧
      (∀ r, r ≠ i → x r = z r) ∧ lifetime x (n+1) ≠ lifetime z (n+1) := by
  obtain ⟨bound, j, early, lo, hi⟩ := margin
  let U := (univ : Finset (Fin S)).erase i
  have uc : U.card + 1 = S := by simpa [U] using card_erase_add_one (mem_univ i)
  have sub : others y j i ⊆ U := fun r hr => mem_erase.mpr ⟨(mem_erase.mp hr).1, mem_univ r⟩
  obtain ⟨W, E, wu, wc, ec, _, unchanged⟩ := adjust sub (by omega : n ≤ U.card) lo hi
  let write (V : Finset (Fin S)) : Trace S T :=
    fun r t => if t = j then decide (r ∈ V) else y r t
  have col (V : Finset (Fin S)) : total (write V) j = V.card := by
    rw [← card_votes]; congr 1; ext r; simp [mem_votes, write]
  have prev (V : Finset (Fin S)) (t : Fin T) (ht : t.val < j.val) :
      n+1 ≤ total (write V) t := by
    have ne : t ≠ j := by intro h; subst t; omega
    have eq : total (write V) t = total y t := by simp [total, write, ne]
    rw [eq]; exact (lifetime_spec y _).2.1 t (by omega)
  have wi : i ∉ W := fun h => (mem_erase.mp (wu h)).1 rfl
  have valid (V : Finset (Fin S)) (agree : ∀ r, r ≠ i → (r ∈ V ↔ r ∈ W)) :
      M8Audit.rowDist (write V) y ≤ b+1 := by
    apply le_trans (outside_cost (D := insert i E) ?_) ((card_insert_le ..).trans (by omega))
    intro r hr
    have ne : r ≠ i := fun h => hr (h ▸ mem_insert_self ..)
    have out : r ∉ E := fun h => hr (mem_insert_of_mem h)
    have bits : r ∈ V ↔ y r j = true := (agree r ne).trans ((unchanged r out).trans (by
      simp [others, ne, mem_votes]))
    funext t
    by_cases h : t = j
    · subst t; simp [write, bits]
    · simp [write, h]
  have small := valid W (fun _ _ => Iff.rfl)
  have big := valid (insert i W) (fun r hr => by simp [hr])
  have loLife : lifetime (write W) (n+1) = j.val :=
    lifetime_unique (lifetime_spec _ _) ⟨by omega, prev W, fun t ht => by
      have e : t = j := Fin.ext ht
      simp [e, col, wc]⟩
  refine ⟨write W, write (insert i W), small, big, ?_, ?_⟩
  · intro r hr; funext t; simp [write, hr]
  · intro eq
    have ff := (lifetime_spec (write (insert i W)) (n+1)).2.2 j (loLife.symm.trans eq)
    rw [col, card_insert_of_notMem wi, wc] at ff; omega

/-- The decoder exists exactly for supersets of the explicit margin rows.
The radius and threshold successors cover every positive budget and threshold. -/
theorem general_minimal_audit (y : Trace S T) (b n : Nat) (A : Mask S) :
    HasDecoder (fun x => M8Audit.rowDist x y ≤ b+1) (n+1) A ↔
      ∀ i, Margin y b n i → A i = true := by
  rw [decoder_iff]
  constructor
  · intro identifies i hm
    obtain ⟨x,z,xv,zv,edge,ne⟩ := margin_witness hm
    by_contra ha
    exact ne (identifies x z xv zv (fun r hr => congrFun (edge r (by
      intro eq; subst r; exact ha hr))))
  · intro hits x z xv zv agree
    have patchEq : M8Audit.patch A x y = M8Audit.patch A z y := by
      funext r t
      cases ha : A r <;> simp [M8Audit.patch, ha, agree r]
    exact (to_patch hits x xv).symm.trans (patchEq ▸ to_patch hits z zv)

def required (y : Trace S T) (b n : Nat) : Finset (Fin S) :=
  univ.filter fun i => decide (n+1 ≤ S) &&
    (List.finRange T).any (fun j => decide (j.val ≤ lifetime y (n+1) ∧
      (others y j i).card ≤ n+b ∧ n ≤ (others y j i).card+b))

theorem mem_required (y : Trace S T) (b n : Nat) (i : Fin S) :
    i ∈ required y b n ↔ Margin y b n i := by
  simp [required, Margin, List.any_eq_true, List.finRange, List.mem_ofFn]

/-- Equality in the size bound determines the fixed audit uniquely. -/
theorem unique_minimum (y : Trace S T) (b n : Nat) (A : Mask S) :
    HasDecoder (fun x => M8Audit.rowDist x y ≤ b+1) (n+1) A ↔
      required y b n ⊆ rows A := by
  rw [general_minimal_audit]
  change _ ↔ ∀ ⦃i⦄, i ∈ required y b n → i ∈ rows A
  simp [rows, mem_required]

theorem minimum_card_eq (y : Trace S T) (b n : Nat) (A : Mask S)
    (correct : HasDecoder (fun x => M8Audit.rowDist x y ≤ b+1) (n+1) A) :
    (required y b n).card ≤ countRows A ∧
    (countRows A = (required y b n).card ↔ rows A = required y b n) := by
  have sub := (unique_minimum y b n A).mp correct
  rw [← count_rows]
  exact ⟨card_le_card sub, ⟨fun h => (eq_of_subset_of_card_le sub h.le).symm,
    fun h => congrArg Finset.card h⟩⟩

/-- For each proxy column, count uninspected successes and failures separately. -/
def unread (y : Trace S T) (A : Mask S) (j : Fin T) (bit : Bool) : Finset (Fin S) :=
  univ.filter (fun i => A i = false ∧ y i j = bit)

/-- Two tests per column suffice. A positive unaudited stratum can be left
uninspected exactly when the threshold is outside its margin. -/
theorem decoder_iff_column_counts (y : Trace S T) (b n : Nat) (A : Mask S) :
    HasDecoder (fun x => M8Audit.rowDist x y ≤ b+1) (n+1) A ↔
    ∀ j : Fin T, j.val ≤ lifetime y (n+1) → ∀ bit : Bool,
      let c := total y j - (if bit then 1 else 0)
      n+1 ≤ S → c ≤ n+b → n ≤ c+b → (unread y A j bit).card = 0 := by
  rw [general_minimal_audit]
  constructor
  · intro hits j hj bit
    dsimp only
    intro bound lo hi
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i mem
    obtain ⟨ha, hb⟩ : A i = false ∧ y i j = bit := (mem_filter.mp mem).2
    have count := total_split y j i
    rw [hb] at count
    have eq : (others y j i).card = total y j - (if bit then 1 else 0) := by omega
    have seen := hits i ⟨bound, j, hj, eq ▸ lo, eq ▸ hi⟩
    rw [ha] at seen
    contradiction
  · intro clear i margin
    obtain ⟨bound, j, hj, lo, hi⟩ := margin
    cases ha : A i with
    | true => rfl
    | false =>
      have split := total_split y j i
      have count : total y j - (if y i j then 1 else 0) = (others y j i).card := by omega
      have zero := clear j hj (y i j) bound (count ▸ lo) (count ▸ hi)
      have mem : i ∈ unread y A j (y i j) := by simp [unread, ha]
      simp [Finset.card_eq_zero.mp zero] at mem

theorem zero_threshold_decoder (y : Trace S T) (k : Nat) (A : Mask S) :
    HasDecoder (fun x => M8Audit.rowDist x y ≤ k) 0 A := by
  refine ⟨fun _ => T, fun x _ _ _ => ?_⟩
  change T = lifetime x 0
  exact lifetime_unique ⟨by omega, fun _ _ => Nat.zero_le _, fun j h => by omega⟩
    (lifetime_spec x 0)

#print axioms decoder_iff_column_counts
#print axioms zero_threshold_decoder
#print axioms general_minimal_audit
#print axioms mem_required
#print axioms unique_minimum
#print axioms minimum_card_eq
end M8General
