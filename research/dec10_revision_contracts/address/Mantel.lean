import Std

namespace LocalRevision.PairCover

/-- Number of unordered graph edges on a duplicate-free list. -/
def edges (e : α → α → Bool) : List α → Nat
  | [] => 0
  | a :: xs => xs.countP (e a) + edges e xs

theorem edges_perm (e : α → α → Bool) (symm : ∀ i j, e i j = e j i)
    {xs ys : List α} (h : xs.Perm ys) : edges e xs = edges e ys := by
  induction h with
  | nil => rfl
  | cons i perm ih => simp only [edges, perm.countP_eq (e i), ih]
  | swap a b l => simp only [edges, List.countP_cons, symm a b]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def cap : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => cap n + n + 1

theorem cap_step : ∀ n, cap n ≤ cap (n+1)
  | 0 => by decide
  | 1 => by decide
  | n+2 => by
    have := cap_step n
    change cap n + n + 1 ≤ cap (n+1) + (n+1) + 1
    omega

theorem cap_balanced (m : Nat) :
    cap (2*m) = m*m ∧ cap (2*m+1) = m*(m+1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rcases ih with ⟨he,ho⟩
    constructor
    · rw [show 2*(m+1) = (2*m)+2 by omega,cap,he]
      simp [Nat.succ_mul,Nat.mul_succ]; omega
    · rw [show 2*(m+1)+1 = (2*m+1)+2 by omega,cap,ho]
      simp [Nat.succ_mul,Nat.mul_succ]; omega

theorem disjoint_adjacent_counts (e : α → α → Bool) (a b : α)
    (disj : ∀ c, e a c = true → e b c = true → False) (l : List α) :
    l.countP (e a) + l.countP (e b) ≤ l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.countP_cons,List.length_cons]
    cases ha : e a i <;> cases hb : e b i <;> simp_all
    all_goals first | omega | exact False.elim (disj _ ha hb)

/-- Mantel upper bound: arbitrary finite undirected triangle-free graphs.
    Edge predicate may be defined on a larger type than l. -/
theorem mantel_bound (e : α → α → Bool) (symm : ∀ a b, e a b = e b a)
    (triangleFree : ∀ a b c, e a b = true → e a c = true → e b c = true → False)
    (l : List α) : edges e l ≤ cap l.length := by
  classical
  match l with
  | [] => exact Nat.le_refl 0
  | a::xs =>
    by_cases h : ∃ b ∈ xs, e a b = true
    · obtain ⟨b,hb,hab⟩ := h
      let ys := xs.erase b
      have perm : xs.Perm (b :: ys) := List.perm_cons_erase hb
      have plen : xs.length = ys.length+1 := perm.length_eq
      have rec := mantel_bound e symm triangleFree ys
      have cnt := disjoint_adjacent_counts e a b (fun c => triangleFree a b c hab) ys
      rw [edges_perm e symm (perm.cons a)]
      simp only [edges, List.countP_cons_of_pos hab, List.length_cons]
      rw [plen,cap]
      omega
    · have nz : xs.countP (e a) = 0 := by
        rw [List.countP_eq_zero]
        simpa using h
      have rec := mantel_bound e symm triangleFree xs
      simp only [edges,nz,Nat.zero_add,List.length_cons]
      exact Nat.le_trans rec (cap_step xs.length)
termination_by l.length
decreasing_by
  · change ys.length < xs.length + 1; omega
  · change xs.length < xs.length + 1; omega

/-- A patch family covers all triples iff its omitted unordered pairs are
    triangle free (on distinct addresses). The balanced construction covers
    triples since three binary colors always have a same-color pair. -/
theorem same_color_pair (a b c : Bool) : a=b ∨ a=c ∨ b=c := by
  cases a <;> cases b <;> cases c <;> decide

def pairs : Nat → Nat
  | 0 => 0
  | n+1 => n + pairs n

theorem complement_sum (e : α → α → Bool) (xs : List α) :
    edges e xs + edges (fun i j => !(e i j)) xs = pairs xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have hc := List.length_eq_countP_add_countP (e a) (l := xs)
    have eqn : (fun i => decide (¬ e a i = true)) = (fun i => !(e a i)) := by
      funext i; cases e a i <;> decide
    rw [eqn] at hc
    simp only [edges,List.length_cons,pairs]
    omega

/-- Requiring all triples to contain a marked pair costs at least
    C(n,2)-floor(n²/4) distinct marked pairs. The marked relation has true
    diagonal by convention; it is not counted for a nodup address list. -/
theorem pair_cover_lower (e : α → α → Bool) (symm : ∀ i j, e i j = e j i)
    (diag : ∀ i, e i i = true)
    (cover : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → e a b = true ∨ e a c = true ∨ e b c = true)
    (xs : List α) : pairs xs.length ≤ edges e xs + cap xs.length := by
  let g (i j : α) := !(e i j)
  have hs : ∀ i j, g i j = g j i := by intro i j; simp [g, symm i j]
  have ht : ∀ a b c, g a b = true → g a c = true → g b c = true → False := by
    intro a b c hab hac hbc
    by_cases ab : a = b
    · subst b; simp [g,diag] at hab
    by_cases ac : a = c
    · subst c; simp [g,diag] at hac
    by_cases bc : b = c
    · subst c; simp [g,diag] at hbc
    rcases cover a b c ab ac bc with h | h | h <;> simp_all [g]
  have hb := mantel_bound g hs ht xs
  have hc := complement_sum e xs
  change edges (fun i j => !(e i j)) xs ≤ cap xs.length at hb
  omega

theorem diff_single_color (b : Bool) (n : Nat) :
    edges (fun i j : Bool => i != j) (List.replicate n b) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,edges,List.countP_replicate,ih]

/-- List positions are distinct vertices, colors only describe the two parts.
    All omitted pairs go across the cut. -/
theorem cut_edges (m n : Nat) :
    edges (fun i j : Bool => i != j)
      (List.replicate m false ++ List.replicate n true) = m*n := by
  induction m with
  | zero => simpa using diff_single_color true n
  | succ m ih =>
    simp [List.replicate_succ,edges,List.countP_append,List.countP_replicate,ih,Nat.succ_mul,Nat.add_comm]

theorem same_color_count (m n : Nat) :
    edges (fun i j : Bool => i == j)
      (List.replicate m false ++ List.replicate n true) + m*n = pairs (m+n) := by
  let colors := List.replicate m false ++ List.replicate n true
  have hc := complement_sum (fun i j : Bool => i == j) colors
  have he : (fun i j : Bool => !(i == j)) = (fun i j : Bool => i != j) := by
    funext i j; cases i <;> cases j <;> decide
  rw [he,cut_edges] at hc
  simpa [colors] using hc

#print axioms cap_step
#print axioms disjoint_adjacent_counts
#print axioms complement_sum
#print axioms diff_single_color
#print axioms cut_edges
#print axioms pair_cover_lower
#print axioms same_color_count
#print axioms edges_perm
#print axioms cap_balanced
#print axioms mantel_bound
#print axioms same_color_pair

end LocalRevision.PairCover
