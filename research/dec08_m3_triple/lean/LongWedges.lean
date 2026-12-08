import Std

/-! Finite incidence certificates for the moving-triple density increment.
Lists contain the original integer labels, translated into nonnegative integers.
The threshold s is an integer; long pairs have separation at least s+1. -/
namespace M3Dec08Wedges

def gap (a b : Nat) : Nat := a-b + (b-a)
def bit (p : Bool) : Nat := if p then 1 else 0
def ws {α : Type} (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum

private theorem nilws {α} (f : α → Nat) : ws [] f = 0 := rfl
private theorem consws {α} (x : α) (xs : List α) (f : α → Nat) :
    ws (x::xs) f = f x + ws xs f := rfl
private theorem addws {α} (xs : List α) (f g : α → Nat) :
    ws xs (fun i => f i + g i) = ws xs f + ws xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [consws, ih]; omega
private theorem mulws {α} (xs : List α) (k : Nat) (f : α → Nat) :
    ws xs (fun i => k * f i) = k * ws xs f := by
  induction xs with
  | nil => simp [ws]
  | cons x xs ih => simp [consws, ih, Nat.mul_add]
private theorem constws {α} (xs : List α) (k : Nat) :
    ws xs (fun _ => k) = xs.length*k := by
  induction xs with
  | nil => simp [ws]
  | cons x xs ih => simp [consws, ih, Nat.add_mul]; omega
private theorem monows {α} (xs : List α) (f g : α → Nat)
    (h : ∀ i ∈ xs, f i ≤ g i) : ws xs f ≤ ws xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h _ (by simp)) (ih (by intro i hi; exact h i (by simp [hi])))
private theorem eqws {α} (xs : List α) (f g : α → Nat)
    (h : ∀ i ∈ xs, f i = g i) : ws xs f = ws xs g :=
  Nat.le_antisymm (monows _ _ _ (by intro i hi; rw [h i hi]; omega))
    (monows _ _ _ (by intro i hi; rw [h i hi]; omega))
private theorem swap {α β} (xs : List α) (ys : List β) (f : α → β → Nat) :
    ws xs (fun i => ws ys (f i)) = ws ys (fun j => ws xs (fun i => f i j)) := by
  induction xs with
  | nil => simp only [nilws,constws,Nat.mul_zero]
  | cons x xs ih => simp only [consws,addws,ih]

private theorem count_filter (xs : List Nat) (f : Nat → Bool) :
    ws xs (fun x => bit (f x)) = (xs.filter f).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [consws, ih]
    cases h : f x <;> simp [h,bit] <;> omega

def edges (rows cols : List Nat) (e : Nat → Nat → Bool) :=
  ws rows (fun i => ws cols (fun j => bit (e i j)))
def nearDeg (cols : List Nat) (row : Nat → Bool) (j s : Nat) :=
  ws cols (fun k => bit (row k && decide (gap j k ≤ s)))
def farDeg (cols : List Nat) (row : Nat → Bool) (j s : Nat) :=
  ws cols (fun k => bit (row k && decide (s < gap j k)))
def longW (rows cols : List Nat) (e : Nat → Nat → Bool) (s : Nat) :=
  ws rows (fun i => ws cols (fun j => bit (e i j) * farDeg cols (e i) j s))
def rect (rows cols : List Nat) (e : Nat → Nat → Bool) (m : Nat) : Prop :=
  ∀ i ∈ rows, ∀ i' ∈ rows, ∀ j ∈ cols, ∀ j' ∈ cols,
    e i j = true → e i' j = true → e i j' = true → e i' j' = true →
    gap i i' * gap j j' ≤ m

private theorem span_length (xs : List Nat) (q : Nat) (hn : xs.Nodup)
    (h : ∀ i ∈ xs, ∀ i' ∈ xs, gap i i' ≤ q) : xs.length ≤ 2*q+1 := by
  cases xs with
  | nil => simp
  | cons a xs =>
    have sub : (a::xs) ⊆ List.range' (a-q) (2*q+1) := by
      intro i hi
      have h' := h i hi a (by simp)
      unfold gap at h'
      apply List.mem_range'.2
      exact ⟨i-(a-q), by omega, by simp; omega⟩
    simpa using hn.length_le_of_subset sub

/-- Spacing and the four-edge area cap bound every long pair's common rows. -/
theorem common_bound (rows cols : List Nat) (e : Nat → Nat → Bool) (m s j k : Nat)
    (hn : rows.Nodup) (hr : rect rows cols e m) (hj : j ∈ cols)
    (hk : k ∈ cols) (hl : s < gap j k) :
    ws rows (fun i => bit (e i j && e i k)) ≤ 2*(m/(s+1))+1 := by
  rw [count_filter]
  let common := rows.filter (fun i => e i j && e i k)
  have hnd : common.Nodup := List.Sublist.nodup (List.filter_sublist (p := _) (l := _)) hn
  apply span_length _ _ hnd
  intro i hi i' hi'
  have h1 := List.mem_filter.mp hi
  have h2 := List.mem_filter.mp hi'
  have h3 := Bool.and_eq_true_iff.mp h1.2
  have h4 := Bool.and_eq_true_iff.mp h2.2
  apply (Nat.le_div_iff_mul_le (by omega : 0 < s+1)).2
  exact Nat.le_trans (Nat.mul_le_mul_left _ hl)
    (hr i h1.1 i' h2.1 j hj k hk h3.1 h4.1 h3.2 h4.2)

/-- Count ordered long wedges by their two column endpoints. -/
theorem long_wedge_cap (rows cols : List Nat) (e : Nat → Nat → Bool) (m s : Nat)
    (hn : rows.Nodup) (hr : rect rows cols e m) :
    longW rows cols e s ≤ cols.length^2 * (2*(m/(s+1))+1) := by
  let hfun := fun i j k => bit (e i j) * bit (e i k && decide (s < gap j k))
  have rep : longW rows cols e s =
      ws cols (fun j => ws cols (fun k => ws rows (fun i => hfun i j k))) := by
    unfold longW farDeg
    simp only [←mulws]
    rw [swap rows cols]
    apply eqws
    intro j _
    exact swap rows cols (fun i k => hfun i j k)
  rw [rep]
  let cap := 2*(m/(s+1))+1
  have bound (j) (hj : j ∈ cols) (k) (hk : k ∈ cols) :
      ws rows (fun i => hfun i j k) ≤ cap := by
    by_cases h : s < gap j k
    · have p (i) : hfun i j k = bit (e i j && e i k) := by
        cases h1 : e i j <;> cases h2 : e i k <;> simp [hfun, h, h1, h2, bit]
      simp only [p]
      exact common_bound rows cols e m s j k hn hr hj hk h
    · simp [hfun,h,bit,constws,cap]
  have row (j) (hj : j ∈ cols) :=
    monows cols (fun k => ws rows (fun i => hfun i j k)) (fun _ => cap) (bound j hj)
  have h := monows cols _ (fun _ => ws cols (fun _ => cap)) row
  simpa only [constws, Nat.pow_two, Nat.mul_assoc] using h


private theorem near_far (cols : List Nat) (row : Nat → Bool) (j s : Nat) :
    nearDeg cols row j s + farDeg cols row j s = ws cols (fun k => bit (row k)) := by
  unfold nearDeg farDeg
  rw [←addws]
  apply eqws
  intro k _
  cases he : row k <;> by_cases hg : gap j k ≤ s <;> simp_all [bit]

def bad (cols : List Nat) (row : Nat → Bool) (j s k : Nat) : Nat :=
  if nearDeg cols row j s < k then bit (row j) else 0

/-- On low-degree rows pay a quadratic vertex cost. On all other rows
each incidence with fewer than k short neighbors pays k from its far wedges. -/
theorem bad_charge_row (cols : List Nat) (row : Nat → Bool) (s k : Nat) :
    k * ws cols (fun j => bad cols row j s k) ≤ 2*k*k +
       ws cols (fun j => bit (row j) * farDeg cols row j s) := by
  by_cases hd : ws cols (fun j => bit (row j)) < 2*k
  · have point (j) (_ : j ∈ cols) : bad cols row j s k ≤ bit (row j) := by
      unfold bad
      split <;> omega
    have h := Nat.mul_le_mul_left k (monows cols _ _ point)
    have hc := Nat.mul_le_mul_left k (Nat.le_of_lt hd)
    grind
  · rw [←mulws]
    have point (j) (_ : j ∈ cols) : k*bad cols row j s k ≤ bit (row j)*farDeg cols row j s := by
      unfold bad
      split
      · next hh =>
        have hn := near_far cols row j s
        have hf : k ≤ farDeg cols row j s := by omega
        simpa [Nat.mul_comm] using Nat.mul_le_mul_right (bit (row j)) hf
      · simp
    have h := monows cols _ _ point
    omega

def good (rows cols : List Nat) (e : Nat → Nat → Bool) (s k i j : Nat) : Bool :=
  e i j && decide (k ≤ nearDeg cols (e i) j s) &&
           decide (k ≤ nearDeg rows (fun r => e r j) i s)

private theorem bad_charge (rows cols : List Nat) (e : Nat → Nat → Bool) (s k : Nat) :
    k*ws rows (fun i => ws cols (fun j => bad cols (e i) j s k)) ≤
    rows.length*(2*k*k) + longW rows cols e s := by
  unfold longW
  rw [←mulws]
  have h := monows rows _ _ (fun i _ => bad_charge_row cols (e i) s k)
  simpa only [addws,constws] using h

/-- A single selection bound for both directions on the actual matrix.
Every retained edge in good has at least k neighbors near its other
endpoint, in each of the two distinct integer label orders. -/
theorem central_selection (rows cols : List Nat) (e : Nat → Nat → Bool) (s k : Nat) :
    k*edges rows cols e ≤ k*edges rows cols (good rows cols e s k) +
      (rows.length+cols.length)*(2*k*k) +
      longW rows cols e s + longW cols rows (fun j i => e i j) s := by
  let b := fun i j => bad cols (e i) j s k
  let c := fun j i => bad rows (fun r => e r j) i s k
  have point (i j : Nat) :
      bit (e i j) ≤ bit (good rows cols e s k i j) + b i j + c j i := by
    unfold good b c bad
    by_cases h₁ : k ≤ nearDeg cols (e i) j s <;>
      by_cases h₂ : k ≤ nearDeg rows (fun r => e r j) i s <;>
      cases he : e i j <;> simp_all [bit] <;> omega
  have row (i : Nat) := monows cols _ _ (fun j _ => point i j)
  have addb := monows rows _ _ (fun i _ => row i)
  simp only [addws] at addb
  have h := Nat.mul_le_mul_left k addb
  have h₁ := bad_charge rows cols e s k
  have h₂ := bad_charge cols rows (fun j i => e i j) s k
  change k*ws rows (fun i => ws cols (b i)) ≤ _ at h₁
  change k*ws cols (fun j => ws rows (c j)) ≤ _ at h₂
  rw [← swap rows cols (fun i j => c j i)] at h₂
  unfold edges
  rw [Nat.add_mul]
  simp only [Nat.mul_add] at h
  omega

/-- All inputs to central selection except integer thresholds are the graph,
its distinct labels, and its intrinsic four-edge product bound. -/
theorem curvature_selection (rows cols : List Nat) (e : Nat → Nat → Bool) (m s k : Nat)
    (hrn : rows.Nodup) (hcn : cols.Nodup) (hr : rect rows cols e m) :
    k*edges rows cols e ≤ k*edges rows cols (good rows cols e s k) +
      (rows.length+cols.length)*(2*k*k) +
      (cols.length^2+rows.length^2)*(2*(m/(s+1))+1) := by
  have h₁ := long_wedge_cap rows cols e m s hrn hr
  have ht : rect cols rows (fun j i => e i j) m := by
    intro j hj k hk i hi h hh h₁ h₂ h₃ h₄
    rw [Nat.mul_comm]
    exact hr i hi h hh j hj k hk h₁ h₃ h₂ h₄
  have h₂ := long_wedge_cap cols rows (fun j i => e i j) m s hcn ht
  have h := central_selection rows cols e s k
  simp only [Nat.add_mul] at h ⊢
  omega

#print axioms common_bound
#print axioms long_wedge_cap
#print axioms bad_charge_row
#print axioms central_selection
#print axioms curvature_selection

end M3Dec08Wedges
