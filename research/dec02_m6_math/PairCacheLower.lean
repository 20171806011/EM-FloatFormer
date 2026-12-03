import Capacity

namespace M6.PairCacheLower
open ThresholdLower Capacity

/-- Number of reachable threshold entries passed by a held integer code. Repeated
constants can give skipped ranks but cannot identify two different outputs. -/
private def rank (l : List Nat) (x : Nat) : Nat := l.countP (fun c => decide (c ≤ x))

private theorem rank_mono (l : List Nat) {x y : Nat} (h : x ≤ y) :
    rank l x ≤ rank l y := by
  induction l with
  | nil => simp [rank]
  | cons c t ih =>
    change t.countP _ ≤ t.countP _ at ih
    by_cases hx : c ≤ x <;> by_cases hy : c ≤ y <;> simp_all [rank] <;> omega

private theorem bits_eq_of_rank (l : List Nat) {x y : Nat} (h : x ≤ y)
    (same : rank l x = rank l y) (c : Nat) (hc : c ∈ l) :
    decide (c ≤ x) = decide (c ≤ y) := by
  induction l with
  | nil => simp at hc
  | cons k t ih =>
    have tail := rank_mono t h
    have tx : rank (k::t) x = rank t x + (if k ≤ x then 1 else 0) := by
      by_cases h' : k ≤ x <;> simp [rank, h']
    have ty : rank (k::t) y = rank t y + (if k ≤ y then 1 else 0) := by
      by_cases h' : k ≤ y <;> simp [rank, h']
    have he : (k ≤ x) ↔ (k ≤ y) := by
      constructor
      · omega
      · intro hy
        by_cases hx : k ≤ x
        · exact hx
        · simp only [ite_eq_right hx, Nat.add_zero] at tx
          simp only [ite_eq_left hy] at ty
          omega
    have rt : rank t x = rank t y := by
      simp only [he] at tx
      omega
    rcases List.mem_cons.mp hc with rfl | rest
    · simp [he]
    · exact ih rt rest

def cmp (c x : Nat) : Bool := decide (c ≤ x)

private theorem read_eq_of_rank {H : Nat} (m : Reader H Nat Nat) (T x y : Nat)
    (e : rank (cuts m T) x = rank (cuts m T) y) :
    read m cmp x T = read m cmp y T := by
  apply read_eq
  intro c hc
  rcases Nat.le_total x y with h | h
  · exact bits_eq_of_rank _ h e c hc
  · exact (bits_eq_of_rank _ h e.symm c hc).symm

private def prodList (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map fun y => (x,y)

private theorem prod_length (xs : List α) (ys : List β) :
    (prodList xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [prodList]
  | cons x t ih =>
    change (ys.map (fun y => (x,y)) ++ prodList t ys).length = _
    simp [ih, Nat.succ_mul, Nat.add_comm]

private theorem prod_mem {xs : List α} {ys : List β} {p : α × β} :
    p ∈ prodList xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys := by
  rcases p with ⟨a,b⟩
  simp [prodList]

private theorem prod_nodup {xs : List α} {ys : List β} (hx : xs.Nodup) (hy : ys.Nodup) :
    (prodList xs ys).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    exact hy.map _ (by simp)
  · apply hx.imp
    intro a b hab p hp q hq e
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨z',_,rfl⟩ := List.mem_map.mp hq
    exact hab (congrArg Prod.fst e)

private theorem length_le_of_injection [DecidableEq β] (xs : List α) (ys : List β)
    (f : α → β) (hx : xs.Nodup) (maps : ∀ x ∈ xs, f x ∈ ys)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have hnd := List.nodup_cons.mp hx
    have ha : f a ∈ ys := maps _ (by simp)
    have hpos : 0 < ys.length := List.length_pos_of_mem ha
    have htail := ih (ys.erase (f a)) hnd.2 (by
      intro x hx
      apply (List.mem_erase_of_ne _).mpr
      · exact maps _ (by simp [hx])
      · intro e
        have h := inj x (by simp [hx]) a (by simp) e
        exact hnd.1 (h ▸ hx)) (by
      intro x hx y hy
      exact inj x (by simp [hx]) y (by simp [hy]))
    simp [List.length_erase_of_mem ha] at htail
    simp
    omega

/-- Independent coordinate queries share one arbitrary pre-query encoder. For
both questions the held observation is exactly the queried coordinate. -/
theorem pair_lower (D N s T : Nat) (enc : Nat × Nat → Nat)
    (m : Nat → Bool → Reader (2^s) Nat Nat)
    (within : ∀ x y, x < D → y < D → enc (x,y) < N)
    (correct : ∀ x y, x < D → y < D →
      read (m (enc (x,y)) false) cmp x T = x ∧
      read (m (enc (x,y)) true) cmp y T = y) :
    D * D ≤ N * (capacity s T * capacity s T) := by
  let K := capacity s T
  let src := prodList (List.range D) (List.range D)
  let dest := prodList (List.range N) (prodList (List.range K) (List.range K))
  let lift := fun (p : Nat × Nat) =>
    (enc p, rank (cuts (m (enc p) false) T) p.1, rank (cuts (m (enc p) true) T) p.2)
  have bound : ∀ (r : Reader (2^s) Nat Nat) x, rank (cuts r T) x < K := by
    intro r x
    have h1 : rank (cuts r T) x ≤ (cuts r T).length := List.countP_le_length
    have h2 := cuts_length r T
    have h3 := closedForm s T
    dsimp [K]
    omega
  have inSrc : ∀ p : Nat × Nat, p ∈ src ↔ p.1 < D ∧ p.2 < D := by
    intro p
    simp [src, prod_mem]
  have h := length_le_of_injection src dest lift (prod_nodup List.nodup_range List.nodup_range) (by
    intro p hp
    have hp' := (inSrc p).mp hp
    simp only [dest, prod_mem, List.mem_range, lift]
    exact ⟨within p.1 p.2 hp'.1 hp'.2, bound _ _, bound _ _⟩) (by
    rintro ⟨a,b⟩ hp ⟨a',b'⟩ hq he
    obtain ⟨ha,hb⟩ := (inSrc _).mp hp
    obtain ⟨ha',hb'⟩ := (inSrc _).mp hq
    have cp := correct a b ha hb
    have cq := correct a' b' ha' hb'
    simp only [lift, Prod.mk.injEq] at he
    obtain ⟨em, e1, e2⟩ := he
    rw [em] at cp e1 e2
    exact Prod.ext (cp.1.symm.trans ((read_eq_of_rank _ _ _ _ e1).trans cq.1))
      (cp.2.symm.trans ((read_eq_of_rank _ _ _ _ e2).trans cq.2)))
  simpa only [src, dest, prod_length, List.length_range, K] using h

private theorem misses_a_rank {s T D : Nat} (big : capacity s T < D)
    (r : Reader (2^s) Nat Nat) : ∃ x < D, read r cmp x T ≠ x := by
  classical
  apply Classical.byContradiction
  intro no
  have ok : ∀ x < D, read r cmp x T = x := by
    intro x hx
    apply Classical.byContradiction
    intro h
    exact no ⟨x, hx, h⟩
  have hd : D > 0 := by omega
  have hb := ordered_capacity r cmp id (by
    intro c i hi
    simp [cmp] at hi ⊢
    omega) T (D-1) (by
    intro i hi
    simp only [id_eq]
    rw [ok i (by omega), ok (i+1) (by omega)]
    omega)
  rw [closedForm] at hb
  omega

/-- With two messages the area bound alone can be loose. Select a missed first
coordinate for message 0 and a missed second coordinate for message 1. -/
theorem two_messages (D s T : Nat) (enc : Nat × Nat → Nat)
    (m : Nat → Bool → Reader (2^s) Nat Nat)
    (within : ∀ x y, x < D → y < D → enc (x,y) < 2)
    (correct : ∀ x y, x < D → y < D →
      read (m (enc (x,y)) false) cmp x T = x ∧
      read (m (enc (x,y)) true) cmp y T = y) : D ≤ capacity s T := by
  apply Nat.le_of_not_gt
  intro big
  obtain ⟨x,hx,m0⟩ := misses_a_rank big (m 0 false)
  obtain ⟨y,hy,m1⟩ := misses_a_rank big (m 1 true)
  have out := correct x y hx hy
  have bound := within x y hx hy
  have options : enc (x,y) = 0 ∨ enc (x,y) = 1 := by omega
  rcases options with z | o
  · rw [z] at out
    exact m0 out.1
  · rw [o] at out
    exact m1 out.2

#print axioms pair_lower
#print axioms two_messages
end M6.PairCacheLower
