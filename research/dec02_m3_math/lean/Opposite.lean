import FourCycles

/-! Counts ordered rectangles through an initial corner using two short
strips and a local window of edges. The window's edge bound and the
geometric product bound are explicit hypotheses. -/
namespace M3Opposite
open M3Rectangles

private theorem sum_le {n : Nat} {f g : Nat → Int} (h : ∀ i, i<n → f i ≤ g i) :
    total n f ≤ total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have h₁ := ih (by intro i hi; exact h i (by omega))
    have h₂ := h n (by omega)
    simp only [total]
    omega

private theorem sum_eq {n : Nat} {f g : Nat → Int} (h : ∀ i, i<n → f i = g i) :
    total n f = total n g := Int.le_antisymm
      (sum_le (by intro i hi; rw [h i hi]; exact Int.le_refl _))
      (sum_le (by intro i hi; rw [h i hi]; exact Int.le_refl _))

private theorem sum_add (n : Nat) (f g : Nat → Int) :
    total n (fun i => f i+g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

private theorem sum_mul (n : Nat) (c : Int) (f : Nat → Int) :
    total n (fun i => c*f i) = c*total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, ih]; grind

private theorem sum_const (n : Nat) (c : Int) :
    total n (fun _ => c) = (n:Int)*c := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total, ih, Int.add_mul]

private theorem sum_swap (n m : Nat) (f : Nat → Nat → Int) :
    total n (fun i => total m (f i)) = total m (fun j => total n (fun i => f i j)) := by
  induction n with
  | zero => simp [total, sum_const]
  | succ n ih => simp only [total, ih]; exact (sum_add m _ _).symm

def gap (x y : Int) : Nat := (x-y).natAbs

def hit (b : Bool) : Int := if b then 1 else 0

/-- Indicator of a closed coordinate strip on original integer bin labels;
the indexing of the occupied rows/columns can be nonconsecutive. -/
abbrev strip (coord : Nat → Int) (i k U : Nat) := gap (coord i) (coord k) ≤ U

/-- A bound on coordinate-difference product sends all remaining corners
into a square of integer radius V when U*V dominates that bound. -/
theorem long_window (x y U V L : Nat) (hx : U<x) (hy : U<y)
    (hp : x*y ≤ L) (hL : L ≤ U*V) : x ≤ V ∧ y ≤ V := by
  have hh (a b : Nat) (ha : U<a) (hb : U<b) (hm : a*b ≤ L) : a ≤ V := by
    by_cases hd : a ≤ V
    · exact hd
    · have ha₁ : V < a := by omega
      have h₁ := Nat.mul_le_mul_right V (Nat.le_of_lt hb)
      have h₂ := Nat.mul_lt_mul_of_pos_left ha₁ (by omega : 0 < b)
      have h₃ : b*a = a*b := Nat.mul_comm _ _
      omega
  exact ⟨hh x y hx hy hp, hh y x hy hx (by simpa [Nat.mul_comm] using hp)⟩

def window (I J : Nat) (edges : Nat → Nat → Bool) (X Y : Nat → Int)
    (i j V : Nat) : Int :=
  total I (fun k => total J (fun l =>
    if strip X i k V ∧ strip Y j l V then hit (edges k l) else 0))

def through (I J : Nat) (edges : Nat → Nat → Bool) (i j : Nat) : Int :=
  total I (fun k => total J (fun l => hit (edges i j && edges k j && edges i l && edges k l)))

/-- Per initial corner the two short strips contribute at most SJ and SI.
All remaining opposite corners are edges in one V-window. -/
theorem through_bound (I J : Nat) (edges : Nat → Nat → Bool) (X Y : Nat → Int)
    (i j U V L : Nat) (S M : Int)
    (hX : total I (fun k => if strip X i k U then 1 else 0) ≤ S)
    (hY : total J (fun l => if strip Y j l U then 1 else 0) ≤ S)
    (hp : ∀ k<I, ∀ l<J, (edges i j && edges k j && edges i l && edges k l) = true →
      gap (X i) (X k) * gap (Y j) (Y l) ≤ L)
    (hL : L ≤ U*V) (hm : window I J edges X Y i j V ≤ M) :
    through I J edges i j ≤ S*((I:Int)+(J:Int))+M := by
  let sx := fun k => if strip X i k U then (1:Int) else 0
  let sy := fun l => if strip Y j l U then (1:Int) else 0
  let win := fun k l => if strip X i k V ∧ strip Y j l V then hit (edges k l) else 0
  have ht : through I J edges i j ≤ total I (fun k => total J (fun l => sx k + sy l + win k l)) := by
    apply sum_le
    intro k hk
    apply sum_le
    intro l hl
    have hn : 0 ≤ win k l := by dsimp [win,hit]; split <;> (try split) <;> omega
    have hx : 0 ≤ sx k := by dsimp [sx]; split <;> omega
    have hy : 0 ≤ sy l := by dsimp [sy]; split <;> omega
    cases h : (edges i j && edges k j && edges i l && edges k l) with
    | false => simp [hit]; omega
    | true =>
      have he : edges k l = true := (Bool.and_eq_true_iff.mp h).2
      by_cases h₁ : strip X i k U
      · have : sx k = 1 := by simp [sx,h₁]
        simp only [hit,ite_true]; omega
      by_cases h₂ : strip Y j l U
      · have : sy l = 1 := by simp [sy,h₂]
        simp only [hit,ite_true]; omega
      obtain ⟨hx',hy'⟩ := long_window _ _ U V L
        (by dsimp [strip] at h₁; omega) (by dsimp [strip] at h₂; omega)
        (hp k hk l hl h) hL
      have : win k l = 1 := by simp [win,strip,hx',hy',he,hit]
      simp only [hit,ite_true]; omega
  have h' : total I (fun k => total J (fun l => sx k+sy l+win k l)) =
      (J:Int)*total I sx + (I:Int)*total J sy + window I J edges X Y i j V := by
    simp only [sum_add,sum_const,sum_mul,window,win]
  rw [h'] at ht
  have h₁ := Int.mul_le_mul_of_nonneg_left hX (by omega : (0:Int) ≤ J)
  have h₂ := Int.mul_le_mul_of_nonneg_left hY (by omega : (0:Int) ≤ I)
  dsimp [sx,sy] at ht
  grind

/-- Re-index the fourfold Boolean count by an initial and an opposite
corner. Includes coincidences in either index. -/
theorem by_initial_corner (I J : Nat) (edges : Nat → Nat → Bool) :
    fourCycles I J edges = total J (fun j => total I (fun i => through I J edges i j)) := by
  unfold fourCycles through hit
  rw [sum_swap J I]
  apply sum_eq
  intro i _
  exact sum_swap I J _

/-- Total count with the geometric assumptions evaluated only at occupied
initial corners. The factor is E, the actual number of edges. -/
theorem opposite_count (I J : Nat) (edges : Nat → Nat → Bool) (X Y : Nat → Int)
    (U V L : Nat) (S M : Int)
    (hX : ∀ i<I, total I (fun k => if strip X i k U then 1 else 0) ≤ S)
    (hY : ∀ j<J, total J (fun l => if strip Y j l U then 1 else 0) ≤ S)
    (hp : ∀ i<I, ∀ j<J, ∀ k<I, ∀ l<J, (edges i j && edges k j && edges i l && edges k l) = true →
      gap (X i) (X k)*gap (Y j) (Y l) ≤ L)
    (hL : L ≤ U*V)
    (hm : ∀ i<I, ∀ j<J, edges i j = true → window I J edges X Y i j V ≤ M) :
    fourCycles I J edges ≤ edgeCount I J edges * (S*((I:Int)+(J:Int))+M) := by
  let C := S*((I:Int)+(J:Int))+M
  have h : total J (fun j => total I (fun i => through I J edges i j)) ≤
      total J (fun j => total I (fun i => C*hit (edges i j))) := by
    apply sum_le
    intro j hj
    apply sum_le
    intro i hi
    cases he : edges i j with
    | false => simp [through,he,hit,sum_const]
    | true =>
      simp only [hit,ite_true,Int.mul_one]
      exact through_bound I J edges X Y i j U V L S M (hX i hi) (hY j hj)
        (hp i hi j hj) hL (hm i hi j hj he)
  simp only [sum_mul] at h
  rw [by_initial_corner]
  unfold edgeCount
  unfold hit at h
  exact Int.mul_comm C _ ▸ h

private theorem interval_count (N a b : Nat) :
    total N (fun k => if a ≤ k ∧ k < b then 1 else 0) =
      ((min N b - a : Nat) : Int) := by
  induction N with
  | zero => simp [total]
  | succ N ih => simp only [total,ih]; split <;> omega

/-- Sorting distinct occupied integer labels gives at most 2U+1 labels in
each centered strip, independently of gaps in their support. -/
theorem short_strip_cap (N U i : Nat) (coord : Nat → Int) (hi : i<N)
    (hinc : ∀ k, k+1<N → coord k < coord (k+1)) :
    total N (fun k => if strip coord i k U then 1 else 0) ≤ 2*(U:Int)+1 := by
  have inc (a b : Nat) (hab : a ≤ b) (hb : b<N) :
      (b:Int)-(a:Int) ≤ coord b-coord a := by
    induction b with
    | zero =>
      have ha : a = 0 := by omega
      subst a
      omega
    | succ b ih =>
      by_cases hh : a ≤ b
      · have h₁ := ih hh (by omega)
        have h₂ := hinc b hb
        omega
      · have he : a = b+1 := by omega
        subst a
        omega
  have ht : total N (fun k => if strip coord i k U then 1 else 0) ≤
      total N (fun k => if i-U ≤ k ∧ k < i+U+1 then 1 else 0) := by
    apply sum_le
    intro k hk
    split
    · rename_i h
      unfold strip gap at h
      have hu₁ := Int.le_natAbs (a := coord i-coord k)
      have hu₂ := Int.le_natAbs (a := -(coord i-coord k))
      rw [Int.natAbs_neg] at hu₂
      have span : i-U ≤ k ∧ k < i+U+1 := by
        by_cases hh : i ≤ k
        · have h₁ := inc i k hh hk
          omega
        · have h₁ := inc k i (by omega) hi
          omega
      simp [span]
    · split <;> omega
  rw [interval_count] at ht
  omega

/-- Numeric combination of short/long counting and supersaturation over
strictly increasing occupied bin lists. Geometry enters only via hprod
and window edge capacity hcap. -/
theorem combined (I J : Nat) (edges : Nat → Nat → Bool) (X Y : Nat → Int)
    (U V L : Nat) (M : Int)
    (hX : ∀ k, k+1<I → X k < X (k+1))
    (hY : ∀ k, k+1<J → Y k < Y (k+1))
    (hprod : ∀ i<I, ∀ j<J, ∀ k<I, ∀ l<J, (edges i j && edges k j && edges i l && edges k l) = true →
      gap (X i) (X k)*gap (Y j) (Y l) ≤ L)
    (hL : L ≤ U*V)
    (hcap : ∀ i<I, ∀ j<J, edges i j = true → window I J edges X Y i j V ≤ M) :
    (edgeCount I J edges)^4 ≤
      edgeCount I J edges * ((2*(U:Int)+1)*((I:Int)+(J:Int))+M) * ((I:Int)*(J:Int))^2 := by
  have h := opposite_count I J edges X Y U V L (2*(U:Int)+1) M
    (by intro i hi; exact short_strip_cap I U i X hi hX)
    (by intro j hj; exact short_strip_cap J U j Y hj hY) hprod hL hcap
  have hp := Int.mul_le_mul_of_nonneg_right h (Int.sq_nonneg ((I:Int)*(J:Int)))
  exact Int.le_trans (four_cycle_lower I J edges) hp

/-- Strip estimate through one initial corner using its row and column
degrees: for a short row step, l is a neighbor of the original row i;
for a short column step, k is a neighbor of the original column j. -/
theorem through_degree (I J : Nat) (edges : Nat → Nat → Bool) (X Y : Nat → Int)
    (i j U V L : Nat) (S D M : Int) (hS : 0 ≤ S)
    (hX : total I (fun k => if strip X i k U then 1 else 0) ≤ S)
    (hY : total J (fun l => if strip Y j l U then 1 else 0) ≤ S)
    (hr : total J (fun l => hit (edges i l)) ≤ D)
    (hc : total I (fun k => hit (edges k j)) ≤ D)
    (hp : ∀ k<I, ∀ l<J, (edges i j && edges k j && edges i l && edges k l) = true →
      gap (X i) (X k) * gap (Y j) (Y l) ≤ L)
    (hL : L ≤ U*V) (hm : window I J edges X Y i j V ≤ M) :
    through I J edges i j ≤ 2*S*D+M := by
  let sx := fun k => if strip X i k U then (1:Int) else 0
  let sy := fun l => if strip Y j l U then (1:Int) else 0
  let win := fun k l => if strip X i k V ∧ strip Y j l V then hit (edges k l) else 0
  have ht : through I J edges i j ≤ total I (fun k => total J (fun l =>
      sx k * hit (edges i l) + hit (edges k j)*sy l + win k l)) := by
    apply sum_le
    intro k hk
    apply sum_le
    intro l hl
    have hn : 0 ≤ win k l := by dsimp [win,hit]; split <;> (try split) <;> omega
    have hx : 0 ≤ sx k := by dsimp [sx]; split <;> omega
    have hy : 0 ≤ sy l := by dsimp [sy]; split <;> omega
    have h0 (b : Bool) : 0 ≤ hit b := by cases b <;> decide
    have h1 := Int.mul_nonneg hx (h0 (edges i l))
    have h2 := Int.mul_nonneg (h0 (edges k j)) hy
    cases h : (edges i j && edges k j && edges i l && edges k l) with
    | false => change 0 ≤ sx k * hit (edges i l) + hit (edges k j)*sy l + win k l; omega
    | true =>
      obtain ⟨h3,hw⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨h4,hr'⟩ := Bool.and_eq_true_iff.mp h3
      obtain ⟨_,hc'⟩ := Bool.and_eq_true_iff.mp h4
      simp only [hc',hr',hit,ite_true,Int.mul_one,Int.one_mul]
      by_cases h₁ : strip X i k U
      · have : sx k = 1 := by simp [sx,h₁]
        omega
      by_cases h₂ : strip Y j l U
      · have : sy l = 1 := by simp [sy,h₂]
        omega
      obtain ⟨hx',hy'⟩ := long_window _ _ U V L
        (by dsimp [strip] at h₁; omega) (by dsimp [strip] at h₂; omega)
        (hp k hk l hl h) hL
      have : win k l = 1 := by simp [win,strip,hx',hy',hw,hit]
      omega
  have sum_right (n : Nat) (f : Nat → Int) (a : Int) :
      total n (fun x => f x * a) = total n f * a := by
    simp only [Int.mul_comm (f _) a, sum_mul, Int.mul_comm a (total n f)]
  have heq : total I (fun k => total J (fun l =>
      sx k*hit (edges i l) + hit (edges k j)*sy l + win k l)) =
      total I sx * total J (fun l => hit (edges i l)) +
      total I (fun k => hit (edges k j)) * total J sy + window I J edges X Y i j V := by
    simp only [sum_add,sum_mul,sum_right,window,win]
  rw [heq] at ht
  have hn (n : Nat) (f : Nat → Bool) : 0 ≤ total n (fun x => hit (f x)) := by
    induction n with
    | zero => simp [total]
    | succ n ih =>
      simp only [total]
      have hh : 0 ≤ hit (f n) := by cases f n <;> decide
      omega
  have hsr := Int.mul_le_mul_of_nonneg_right hX (hn J (edges i))
  have hrc := Int.mul_le_mul_of_nonneg_left hr hS
  have hsc := Int.mul_le_mul_of_nonneg_left hY (hn I (fun k => edges k j))
  have hcc := Int.mul_le_mul_of_nonneg_right hc hS
  dsimp [sx,sy] at ht
  grind

/-- Ordered rectangle count for a graph with maximum row and column
degree D. The only geometric inputs are rectangle product and local edge
capacity as in the degree-free result. -/
theorem degree_opposite_count (I J : Nat) (edges : Nat → Nat → Bool) (X Y : Nat → Int)
    (U V L : Nat) (D M : Int)
    (hX : ∀ k, k+1<I → X k < X (k+1))
    (hY : ∀ k, k+1<J → Y k < Y (k+1))
    (hr : ∀ i<I, total J (fun l => hit (edges i l)) ≤ D)
    (hc : ∀ j<J, total I (fun k => hit (edges k j)) ≤ D)
    (hp : ∀ i<I, ∀ j<J, ∀ k<I, ∀ l<J, (edges i j && edges k j && edges i l && edges k l) = true →
      gap (X i) (X k) * gap (Y j) (Y l) ≤ L)
    (hL : L ≤ U*V)
    (hm : ∀ i<I, ∀ j<J, edges i j = true → window I J edges X Y i j V ≤ M) :
    fourCycles I J edges ≤ edgeCount I J edges * (2*(2*(U:Int)+1)*D+M) := by
  let C := 2*(2*(U:Int)+1)*D+M
  have h : total J (fun j => total I (fun i => through I J edges i j)) ≤
      total J (fun j => total I (fun i => C*hit (edges i j))) := by
    apply sum_le
    intro j hj
    apply sum_le
    intro i hi
    cases he : edges i j with
    | false => simp [through,he,hit,sum_const]
    | true =>
      simp only [hit,ite_true,Int.mul_one]
      exact through_degree I J edges X Y i j U V L (2*(U:Int)+1) D M (by omega)
        (short_strip_cap I U i X hi hX) (short_strip_cap J U j Y hj hY)
        (hr i hi) (hc j hj) (hp i hi j hj) hL (hm i hi j hj he)
  simp only [sum_mul] at h
  rw [by_initial_corner]
  unfold edgeCount
  unfold hit at h
  exact Int.mul_comm C _ ▸ h

#print axioms through_degree
#print axioms degree_opposite_count
#print axioms short_strip_cap
#print axioms combined
#print axioms long_window
#print axioms through_bound
#print axioms by_initial_corner
#print axioms opposite_count
end M3Opposite
