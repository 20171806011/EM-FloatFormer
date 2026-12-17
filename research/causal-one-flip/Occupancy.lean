import Arithmetic
namespace FlipBudget

variable {d b l n : Nat} {tag : Word → Reg b} {code : Nat → Reg b}

/-- A non-repeating enumeration (possibly with unused entries) of physical
states covering one fixed-low slice at time 4. -/
structure Cover (d l n : Nat) (tag : Word → Reg b) (code : Nat → Reg b) : Prop where
  unique : ∀ i j, i<n → j<n → code i=code j → i=j
  covers : ∀ i k, i<d → k<d → ∃ t, t<n ∧ tag (new l i k)=code t

def appears (d l : Nat) (tag : Word → Reg b) (code : Nat → Reg b) (i t : Nat) :=
  ∃ k, k<d ∧ tag (new l i k)=code t

noncomputable def incidence (d l : Nat) (tag : Word → Reg b)
    (code : Nat → Reg b) (i t : Nat) := hit (appears d l tag code i t)

theorem rowsum (s : Size d) (low4 : l<4) (sep : Separates d X tag)
    (list : Cover d l n tag code) {i : Nat} (hi : i<d) :
    total n (incidence d l tag code i)=d := by
  have hi_once (t : Nat) :
      total d (fun k => hit (tag (new l i k)=code t)) = incidence d l tag code i t := by
    apply exact_hit
    intro j k x y a c
    by_cases v : j=k
    · exact v
    · exact False.elim (new_ne s sep low4 hi hi x y v (a.trans c.symm))
  have covers (k : Nat) (e : k<d) :
      total n (fun t => hit (tag (new l i k)=code t)) = 1 := by
    rw [exact_hit (fun _ _ x y a c => list.unique _ _ x y (a.symm.trans c))]
    exact hits (list.covers i k hi e)
  calc
    _ = total n (fun t => total d (fun k => hit (tag (new l i k)=code t))) :=
      eq_sum (fun t _ => (hi_once t).symm)
    _ = total d (fun k => total n (fun t => hit (tag (new l i k)=code t))) :=
      sum_swap _ _ _
    _ = total d (fun _ => 1) := eq_sum covers
    _ = _ := by rw [sum_const,Nat.mul_one]

theorem hit_mul (p q : Prop) : hit p*hit q=hit (p∧q) := by
  unfold hit
  split <;> split <;> split <;> grind

theorem rows_intersect (s : Size d) (lo : l<4) (sep : Separates d X tag)
    (mob : ∀ w i, Legal d w → i<d → Sparse (tag w) (tag (i::w)))
    (list : Cover d l n tag code) {i j : Nat} (hi : i<d) (hj : j<d) (ne : i≠j) :
    total n (fun t => incidence d l tag code i t * incidence d l tag code j t) ≤ 2 := by
  have different : tag (old l i) ≠ tag (old l j) := by
    intro eq
    have h := sep (old l i) (old l j) (old_legal s lo hi) (old_legal s lo hj) rfl eq
    rw [old_value lo,old_value lo] at h
    omega
  have edge (r t : Nat) (e : r<d) (h : appears d l tag code r t) :
      Sparse (tag (old l r)) (code t) := by
    obtain ⟨k,hk,h⟩ := h
    rw [←h]
    exact mob _ _ (old_legal s lo e) hk
  simp only [incidence,hit_mul]
  apply two_hits
  intro a c g ha hc hg x y z
  rcases at_most_two different (edge _ _ hi x.1) (edge _ _ hj x.2)
    (edge _ _ hi y.1) (edge _ _ hj y.2) (edge _ _ hi z.1) (edge _ _ hj z.2) with u|u|u
  · exact .inl (list.unique _ _ ha hc u)
  · exact .inr (.inl (list.unique _ _ ha hg u))
  · exact .inr (.inr (list.unique _ _ hc hg u))

theorem energy_bound (d n : Nat) (h : 2≤d) (A : Nat → Nat → Nat)
    (diag : ∀ i, i<d → total n (fun t => A i t * A i t)=d)
    (off : ∀ i j, i<d → j<d → i≠j → total n (fun t => A i t * A j t)≤2) :
    total n (fun t => total d (fun i => A i t) * total d (fun j => A j t)) ≤ d*(3*d-2) := by
  have bound (i : Nat) (hi : i<d) :
      total d (fun j => total n (fun t => A i t * A j t)) ≤ 3*d-2 := by
    have each (j : Nat) (hj : j<d) :
        total n (fun t => A i t * A j t) ≤ 2 + (d-2)*hit (i=j) := by
      by_cases e : i=j
      · subst j; rw [diag i hi,hits rfl,Nat.mul_one]; omega
      · have := off i j hi hj e; omega
    have t := le_sum each
    have once : total d (fun j => hit (i=j))=1 := by
      rw [exact_hit (fun u v _ _ (x : i=u) (y : i=v) => x.symm.trans y)]
      exact hits ⟨i,hi,rfl⟩
    rw [sum_add,sum_const,sum_scale,once,Nat.mul_one] at t
    omega
  calc
    _ = total n (fun t => total d (fun i => total d (fun j => A i t * A j t))) :=
      eq_sum (fun t _ => square_sum _ _)
    _ = total d (fun i => total n (fun t => total d (fun j => A i t * A j t))) := sum_swap _ _ _
    _ = total d (fun i => total d (fun j => total n (fun t => A i t * A j t))) :=
      eq_sum (fun i _ => sum_swap _ _ _)
    _ ≤ total d (fun _ => 3*d-2) := le_sum bound
    _ = _ := sum_const _ _

/-- One low slice necessarily occupies at least ceil(d^3/(3d-2))
different physical words after four ticks, regardless of total bit width. -/
theorem forced_occupancy (s : Size d) (lo : l<4) (sep : Separates d X tag)
    (mob : ∀ w i, Legal d w → i<d → Sparse (tag w) (tag (i::w)))
    (list : Cover d l n tag code) :
    d*d*d ≤ n*(3*d-2) := by
  have size := s.big
  let A := incidence d l tag code
  have unit (i t : Nat) : A i t * A i t = A i t := by
    unfold A incidence hit
    split <;> simp
  have diag (i : Nat) (hi : i<d) : total n (fun t => A i t * A i t) = d := by
    simp only [unit]
    exact rowsum s lo sep list hi
  have off (i j : Nat) (hi : i<d) (hj : j<d) (ne : i≠j) :
      total n (fun t => A i t * A j t) ≤ 2 := rows_intersect s lo sep mob list hi hj ne
  have total_mass : total n (fun t => total d (fun i => A i t))=d*d := by
    rw [sum_swap]
    calc
      _ = total d (fun _ => d) := eq_sum (fun _ e => rowsum s lo sep list e)
      _ = _ := sum_const _ _
  have sq := energy_bound d n (by omega) A diag off
  have eq := cauchy n (fun t => total d (fun i => A i t))
  rw [total_mass] at eq
  have h := Nat.le_trans eq (Nat.mul_le_mul_left n sq)
  apply Nat.le_of_mul_le_mul_left _ (show 0<d by omega)
  calc
    d*(d*d*d) = d*d*(d*d) := by ac_rfl
    _ ≤ n*(d*(3*d-2)) := h
    _ = d*(n*(3*d-2)) := by ac_rfl

theorem disjoint_slices (s : Size d) (sep : Separates d X tag)
    {m i j u v : Nat} (hl : l<4) (hm : m<4) (hlm : l≠m)
    (hi : i<d) (hj : j<d) (hu : u<d) (hv : v<d) :
    tag (new l i u) ≠ tag (new m j v) := by
  intro eq
  have h := sep (new l i u) (new m j v) ⟨old_legal s hl hi,hu⟩ ⟨old_legal s hm hj,hv⟩ rfl eq
  rw [new_value hl,new_value hm] at h
  omega

end FlipBudget

#print axioms FlipBudget.rowsum
#print axioms FlipBudget.hit_mul
#print axioms FlipBudget.rows_intersect
#print axioms FlipBudget.energy_bound
#print axioms FlipBudget.forced_occupancy
#print axioms FlipBudget.disjoint_slices
