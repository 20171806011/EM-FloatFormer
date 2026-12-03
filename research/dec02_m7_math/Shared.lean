import Std

/-! A common frozen binary message routes each late query with its own binary
action. An exchange moves the whole future score vector between message groups.
Scores are integers (a common denominator handles rational weights). -/

namespace M7.Shared

/-- Action 1 takes the increment d over the row's action-0 score b. -/
def score {Q : Type} (qs : List Q) (a : Q → Bool) (b d : Q → Int) : Int :=
  match qs with
  | [] => 0
  | q :: rest => b q + (if a q then d q else 0) + score rest a b d

/-- Each row's utility difference between the two frozen routing profiles. -/
def weight {Q : Type} (qs : List Q) (a₁ a₀ : Q → Bool) (d : Q → Int) : Int :=
  match qs with
  | [] => 0
  | q :: rest => (if a₁ q then d q else 0) - (if a₀ q then d q else 0) +
      weight rest a₁ a₀ d

/-- Common action-0 baselines cancel even when they vary by row and query. -/
theorem swap_identity {Q : Type} (qs : List Q) (a₁ a₀ : Q → Bool)
    (bH dH bL dL : Q → Int) :
    (score qs a₁ bH dH + score qs a₀ bL dL) -
    (score qs a₁ bL dL + score qs a₀ bH dH) =
    weight qs a₁ a₀ dH - weight qs a₁ a₀ dL := by
  induction qs with
  | nil => rfl
  | cons q rest ih => simp only [score, weight]; omega

/-- A disjoint matching at the level of weight occurrences. Each projection
is a permutation of distinct positions (a sublist) of its original group.
Both permutations are independent; the pairing order is unrestricted. -/
structure Legal {α : Type} (hi lo : List α) (k : Nat) (pairs : List (α × α)) : Prop where
  budget : pairs.length ≤ k
  left : ∃ xs, xs.Sublist hi ∧ (pairs.map Prod.fst).Perm xs
  right : ∃ ys, ys.Sublist lo ∧ (pairs.map Prod.snd).Perm ys

def loss (pairs : List (Int × Int)) : Int :=
  match pairs with
  | [] => 0
  | (a,b) :: rest => a - b + loss rest

/-- With hi sorted descending and lo ascending, scan at most k ranks. -/
def radius : Nat → List Int → List Int → Int
  | k + 1, a :: hi, b :: lo => max 0 (a - b) + radius k hi lo
  | _, _, _ => 0

/-- Keep just the beneficial pairs in the scanned ranks. -/
def witness : Nat → List Int → List Int → List (Int × Int)
  | k + 1, a :: hi, b :: lo =>
      if b < a then (a,b) :: witness k hi lo else witness k hi lo
  | _, _, _ => []

private theorem loss_total (ps : List (Int × Int)) :
    loss ps = (ps.map Prod.fst).sum - (ps.map Prod.snd).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    simp [loss, List.sum_cons, ih]
    omega

private theorem perm_total {xs ys : List Int} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [List.sum_cons, ih]
  | swap => simp [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Bound the marginal contribution of lengthening a prefix by one.
The length constraint avoids extending past the end with a spurious zero. -/
private theorem prefix_step (n : Nat) (xs : List Int) (z : Int) (h : n < xs.length) :
    ((∀ x ∈ xs, x ≤ z) → (xs.take (n+1)).sum ≤ z + (xs.take n).sum) ∧
    ((∀ x ∈ xs, z ≤ x) → z + (xs.take n).sum ≤ (xs.take (n+1)).sum) := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      constructor <;> intro hh <;> simpa using hh x (by simp)
  | succ n ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      have hn : n < xs.length := by simpa using h
      obtain ⟨hu, hl⟩ := ih xs hn
      constructor
      · intro hh
        have := hu (fun y hy => hh y (by simp [hy]))
        simp only [List.take_succ_cons, List.sum_cons]
        omega
      · intro hh
        have := hl (fun y hy => hh y (by simp [hy]))
        simp only [List.take_succ_cons, List.sum_cons]
        omega

private theorem sublist_prefix {s xs : List Int} (h : s.Sublist xs) :
    (xs.Pairwise (· ≥ ·) → s.sum ≤ (xs.take s.length).sum) ∧
    (xs.Pairwise (· ≤ ·) → (xs.take s.length).sum ≤ s.sum) := by
  induction h with
  | slnil => simp
  | @cons s xs x h ih =>
    constructor
    · intro hs
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp hs
      have hsum := ih.1 tail
      cases e : s.length with
      | zero => simpa [e] using hsum
      | succ n =>
        have hlen := h.length_le
        have hstep := (prefix_step n xs x (by omega)).1 head
        simp only [e, List.take_succ_cons, List.sum_cons] at *
        omega
    · intro hs
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp hs
      have hsum := ih.2 tail
      cases e : s.length with
      | zero => simpa [e] using hsum
      | succ n =>
        have hlen := h.length_le
        have hstep := (prefix_step n xs x (by omega)).2 head
        simp only [e, List.take_succ_cons, List.sum_cons] at *
        omega
  | cons_cons x h ih =>
    constructor
    · intro hs
      have := ih.1 (List.pairwise_cons.mp hs).2
      simp only [List.length_cons, List.take_succ_cons, List.sum_cons]
      omega
    · intro hs
      have := ih.2 (List.pairwise_cons.mp hs).2
      simp only [List.length_cons, List.take_succ_cons, List.sum_cons]
      omega

private theorem radius_nonneg (k : Nat) (hi lo : List Int) : 0 ≤ radius k hi lo := by
  induction k generalizing hi lo with
  | zero => simp [radius]
  | succ k ih =>
    cases hi <;> cases lo <;> simp [radius]
    rename_i a hi b lo
    have := ih hi lo
    omega

private theorem prefix_bound (n k : Nat) (hi lo : List Int)
    (hk : n ≤ k) (hx : n ≤ hi.length) (hy : n ≤ lo.length) :
    (hi.take n).sum - (lo.take n).sum ≤ radius k hi lo := by
  induction n generalizing k hi lo with
  | zero => simpa using radius_nonneg k hi lo
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases hi with
      | nil => simp at hx
      | cons a hi =>
        cases lo with
        | nil => simp at hy
        | cons b lo =>
          have := ih k hi lo (by omega) (by simpa using hx) (by simpa using hy)
          simp only [List.take_succ_cons, List.sum_cons, radius]
          omega

theorem loss_bound {hi lo : List Int} {k : Nat} {p : List (Int × Int)}
    (desc : hi.Pairwise (· ≥ ·)) (asc : lo.Pairwise (· ≤ ·)) (h : Legal hi lo k p) :
    loss p ≤ radius k hi lo := by
  obtain ⟨hk, ⟨xs, hxs, xp⟩, ⟨ys, hys, yp⟩⟩ := h
  have nx : xs.length = p.length := by simpa using xp.length_eq.symm
  have ny : ys.length = p.length := by simpa using yp.length_eq.symm
  have h₁ := (sublist_prefix hxs).1 desc
  have h₂ := (sublist_prefix hys).2 asc
  rw [nx] at h₁
  rw [ny] at h₂
  have h₃ := prefix_bound p.length k hi lo hk (nx ▸ hxs.length_le) (ny ▸ hys.length_le)
  rw [loss_total, perm_total xp, perm_total yp]
  omega

private theorem empty_legal {α : Type} (hi lo : List α) (k : Nat) : Legal hi lo k [] :=
  ⟨Nat.zero_le _, ⟨[], List.nil_sublist _, .nil⟩, ⟨[], List.nil_sublist _, .nil⟩⟩

theorem witness_legal (k : Nat) (hi lo : List Int) : Legal hi lo k (witness k hi lo) := by
  induction k generalizing hi lo with
  | zero => exact empty_legal _ _ _
  | succ k ih =>
    cases hi with
    | nil => exact empty_legal _ _ _
    | cons a hi =>
      cases lo with
      | nil => exact empty_legal _ _ _
      | cons b lo =>
        obtain ⟨hk, ⟨xs, hx, xp⟩, ⟨ys, hy, yp⟩⟩ := ih hi lo
        simp only [witness]
        split
        · exact ⟨Nat.succ_le_succ hk, ⟨a::xs, hx.cons_cons a, xp.cons a⟩,
              ⟨b::ys, hy.cons_cons b, yp.cons b⟩⟩
        · exact ⟨Nat.le_succ_of_le hk, ⟨xs, hx.cons a, xp⟩, ⟨ys, hy.cons b, yp⟩⟩

theorem witness_loss (k : Nat) (hi lo : List Int) :
    loss (witness k hi lo) = radius k hi lo := by
  induction k generalizing hi lo with
  | zero => rfl
  | succ k ih =>
    cases hi with
    | nil => rfl
    | cons a hi =>
      cases lo with
      | nil => rfl
      | cons b lo =>
        simp only [witness, radius]
        split <;> simp only [loss, ih] <;> omega

/-- Upper bound on all matchings, attained by an explicit legal matching. -/
theorem sharp (k : Nat) (hi lo : List Int)
    (desc : hi.Pairwise (· ≥ ·)) (asc : lo.Pairwise (· ≤ ·)) :
    (∀ p, Legal hi lo k p → loss p ≤ radius k hi lo) ∧
    (∃ p, Legal hi lo k p ∧ loss p = radius k hi lo) :=
  ⟨fun _ hp => loss_bound desc asc hp, ⟨_, witness_legal k hi lo, witness_loss k hi lo⟩⟩

/-- Project a matching of actual row IDs to a matching of weight occurrences. -/
def weightsOf {R : Type} (w : R → Int) (p : List (R × R)) : List (Int × Int) :=
  p.map (fun (i,j) => (w i, w j))

private theorem map_legal {R : Type} (w : R → Int) {hi lo : List R} {k : Nat}
    {p : List (R × R)} (h : Legal hi lo k p) :
    Legal (hi.map w) (lo.map w) k (weightsOf w p) := by
  obtain ⟨hk, ⟨xs, hx, xp⟩, ⟨ys, hy, yp⟩⟩ := h
  refine ⟨by simpa [weightsOf] using hk, ⟨xs.map w, hx.map w, ?_⟩,
      ⟨ys.map w, hy.map w, ?_⟩⟩
  · simpa [weightsOf, List.map_map, Function.comp_def] using xp.map w
  · simpa [weightsOf, List.map_map, Function.comp_def] using yp.map w

/-- Construct a matching on the original rows, retaining their identities and
all query outcomes bundled in the row, even when weights tie. -/
def rowWitness {R : Type} (w : R → Int) : Nat → List R → List R → List (R × R)
  | k+1, a::hi, b::lo =>
      if w b < w a then (a,b) :: rowWitness w k hi lo else rowWitness w k hi lo
  | _, _, _ => []

private theorem row_witness_spec {R : Type} (w : R → Int) (k : Nat) (hi lo : List R) :
    Legal hi lo k (rowWitness w k hi lo) ∧
    weightsOf w (rowWitness w k hi lo) = witness k (hi.map w) (lo.map w) := by
  induction k generalizing hi lo with
  | zero => exact ⟨empty_legal _ _ _, rfl⟩
  | succ k ih =>
    cases hi with
    | nil => exact ⟨empty_legal _ _ _, rfl⟩
    | cons a hi =>
      cases lo with
      | nil => exact ⟨empty_legal _ _ _, rfl⟩
      | cons b lo =>
        obtain ⟨⟨hk, ⟨xs,hx,xp⟩, ⟨ys,hy,yp⟩⟩, eqn⟩ := ih hi lo
        simp only [rowWitness, List.map_cons, witness]
        split
        · constructor
          · exact ⟨Nat.succ_le_succ hk, ⟨a::xs, hx.cons_cons a, xp.cons a⟩,
              ⟨b::ys, hy.cons_cons b, yp.cons b⟩⟩
          · exact congrArg (List.cons (w a,w b)) eqn
        · exact ⟨⟨Nat.le_succ_of_le hk, ⟨xs, hx.cons a, xp⟩, ⟨ys, hy.cons b, yp⟩⟩, eqn⟩

/-- Original routing gain over the frozen comparator on a matching's rows.
The full-panel score adds the identical contribution of unmatched rows. -/
def matchedGain {Q R : Type} (qs : List Q) (a₁ a₀ fixed : Q → Bool)
    (b d : R → Q → Int) (p : List (R × R)) : Int :=
  match p with
  | [] => 0
  | (i,j)::ps =>
      (score qs a₁ (b i) (d i) - score qs fixed (b i) (d i)) +
      (score qs a₀ (b j) (d j) - score qs fixed (b j) (d j)) +
      matchedGain qs a₁ a₀ fixed b d ps

/-- Swapping the original rows moves all their query scores simultaneously.
For the fixed per-query action, both orders have the same comparator sum. -/
theorem matched_gain_identity {Q R : Type} (qs : List Q) (a₁ a₀ fixed : Q → Bool)
    (b d : R → Q → Int) (p : List (R × R)) :
    matchedGain qs a₁ a₀ fixed b d p - matchedGain qs a₁ a₀ fixed b d (p.map Prod.swap)
    = loss (weightsOf (fun i => weight qs a₁ a₀ (d i)) p) := by
  induction p with
  | nil => rfl
  | cons pair ps ih =>
    rcases pair with ⟨i,j⟩
    have one := swap_identity qs a₁ a₀ (b i) (d i) (b j) (d j)
    simp only [List.map_cons, Prod.swap, matchedGain, weightsOf, loss] at *
    omega

/-- Exact worst loss on whole, disjoint row exchanges, measured against a
training-fixed action for each query. The witness is a matching of row IDs. -/
theorem panel_sharp {Q R : Type} (qs : List Q) (a₁ a₀ fixed : Q → Bool)
    (b d : R → Q → Int) (k : Nat) (hi lo : List R)
    (desc : (hi.map (fun i => weight qs a₁ a₀ (d i))).Pairwise (· ≥ ·))
    (asc : (lo.map (fun i => weight qs a₁ a₀ (d i))).Pairwise (· ≤ ·)) :
    let w := fun i => weight qs a₁ a₀ (d i)
    let r := radius k (hi.map w) (lo.map w)
    let drop := fun p => matchedGain qs a₁ a₀ fixed b d p -
      matchedGain qs a₁ a₀ fixed b d (p.map Prod.swap)
    (∀ p, Legal hi lo k p → drop p ≤ r) ∧ (∃ p, Legal hi lo k p ∧ drop p = r) := by
  dsimp only
  let w := fun i => weight qs a₁ a₀ (d i)
  constructor
  · intro p hp
    rw [matched_gain_identity]
    exact loss_bound desc asc (map_legal w hp)
  · obtain ⟨hl,hw⟩ := row_witness_spec w k hi lo
    refine ⟨rowWitness w k hi lo, hl, ?_⟩
    rw [matched_gain_identity]
    exact (congrArg loss hw).trans (witness_loss k _ _)

/-- With original full-panel margin g, subtracting the matched loss updates
that same panel's margin. Strict positivity survives every allowed exchange
exactly when the attained worst loss is below g. -/
theorem panel_positive_iff {Q R : Type} (qs : List Q) (a₁ a₀ fixed : Q → Bool)
    (b d : R → Q → Int) (k : Nat) (hi lo : List R) (g : Int)
    (desc : (hi.map (fun i => weight qs a₁ a₀ (d i))).Pairwise (· ≥ ·))
    (asc : (lo.map (fun i => weight qs a₁ a₀ (d i))).Pairwise (· ≤ ·)) :
    (∀ p, Legal hi lo k p → 0 < g - (matchedGain qs a₁ a₀ fixed b d p -
      matchedGain qs a₁ a₀ fixed b d (p.map Prod.swap))) ↔
    radius k (hi.map (fun i => weight qs a₁ a₀ (d i)))
      (lo.map (fun i => weight qs a₁ a₀ (d i))) < g := by
  obtain ⟨upper, ⟨p,hp,attains⟩⟩ := panel_sharp qs a₁ a₀ fixed b d k hi lo desc asc
  dsimp only at upper attains
  constructor
  · intro h
    have := h p hp
    omega
  · intro h p hp
    have := upper p hp
    omega

end M7.Shared

#print axioms M7.Shared.swap_identity
#print axioms M7.Shared.loss_bound
#print axioms M7.Shared.witness_legal
#print axioms M7.Shared.witness_loss
#print axioms M7.Shared.sharp
#print axioms M7.Shared.matched_gain_identity
#print axioms M7.Shared.panel_sharp

#print axioms M7.Shared.panel_positive_iff
