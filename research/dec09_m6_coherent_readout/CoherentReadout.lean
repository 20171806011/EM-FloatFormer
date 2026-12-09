import Std

namespace CoherentReadout

def sgn (b : Bool) : Int := if b then -1 else 1

theorem phase_port_identity (b : Bool) :
    (1+sgn b)*(1+sgn b) = (1+sgn b)+(1+sgn b) := by
  cases b <;> decide

def parity : List Bool → Bool
  | [] => false
  | x::xs => x ^^ parity xs

theorem parity_append (xs ys : List Bool) :
    parity (xs++ys) = (parity xs ^^ parity ys) := by
  induction xs with
  | nil => simp [parity]
  | cons a as ih =>
    simp only [List.cons_append,parity,ih]
    cases a <;> cases parity as <;> cases parity ys <;> decide

theorem stored_total_recovers_subset (p q : Bool) :
    (p ^^ q) ^^ q = p := by cases p <;> cases q <;> decide

theorem shorter_side_with_spare (n k : Nat) (hk : k≤n) :
    min k (n-k+1) ≤ (n+1)/2 := by omega

theorem complementary_plan_achieves_worst (n : Nat) :
    let k := (n+1)/2
    k≤n ∧ min k (n-k+1)=k := by omega

theorem localized_cost_formula (n k : Nat) (hk : k≤n) :
    n-k+(k+1)/2=n-k/2 := by omega

def weight : List Bool → Nat
  | [] => 0
  | b::xs => b.toNat+weight xs

theorem opposite_masks_fill_the_width (xs : List Bool) :
    weight xs + weight (xs.map (!·)) = xs.length := by
  induction xs with
  | nil => decide
  | cons a as ih =>
    cases a <;> simp [weight] <;> omega

def cube : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (cube n).map (false :: ·) ++ (cube n).map (true :: ·)

theorem full_cube_card (n : Nat) : (cube n).length = 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp [cube, ih, Nat.pow_succ]
    omega

def lowCount (n t : Nat) : Nat := ((cube n).filter (fun q => weight q≤t)).length

set_option maxRecDepth 4096 in
theorem finite_half_dimension_witnesses :
    [(2,0),(3,0),(4,1),(5,1),(6,2),(7,2),(8,3),(9,3)].all
      (fun p => lowCount p.1 p.2 < 2^(p.1-1)) = true := by decide

def maskSign : List Bool → List Bool → Int
  | a::as,b::bs => (if a then sgn b else 1) * maskSign as bs
  | _,_ => 1

def sumFn (f : A→Int) : List A → Int
  | [] => 0
  | x::xs => f x + sumFn f xs

theorem sumFn_append (f : A→Int) (l r : List A) :
    sumFn f (l++r)=sumFn f l+sumFn f r := by
  induction l with
  | nil => simp [sumFn]
  | cons x xs ih => simp [sumFn,ih,Int.add_assoc]

theorem sumFn_map (f : B→Int) (g : A→B) (l : List A) :
    sumFn f (l.map g)=sumFn (fun a => f (g a)) l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sumFn,ih]

theorem sumFn_neg (f : A→Int) (l : List A) :
    sumFn (fun a => -(f a)) l= -(sumFn f l) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [sumFn,ih]
    omega

def inner (m n : List Bool) :=
    sumFn (fun x => maskSign m x*maskSign n x) (cube m.length)

theorem first_bit_inner_factor (a b : Bool) (m n : List Bool) :
    inner (a::m) (b::n)= if a=b then inner m n+inner m n else 0 := by
  unfold inner
  simp only [List.length_cons,cube,sumFn_append,sumFn_map]
  cases a <;> cases b <;>
    simp [maskSign,sgn,Int.neg_mul,Int.mul_neg,Int.neg_mul_neg,sumFn_neg] <;> omega

theorem full_cube_char_orthogonality (m n : List Bool) (hn : m.length=n.length) :
    inner m n = if m=n then (2:Int)^m.length else 0 := by
  induction m generalizing n with
  | nil =>
    cases n with
    | nil => decide
    | cons a as => simp at hn
  | cons a as ih =>
    cases n with
    | nil => simp at hn
    | cons b bs =>
      have hlen : as.length=bs.length := by simp at hn; exact hn
      rw [first_bit_inner_factor, ih bs hlen]
      by_cases h1 : a=b
      · by_cases h2 : as=bs
        · subst b
          subst bs
          simp [Int.pow_succ]
          omega
        · simp [h1,h2]
      · simp [h1]

inductive Tree where
  | leaf (y : Bool)
  | split (i : Nat) (l r : Tree)

def read (x : Nat → Bool) : Tree → Bool
  | .leaf y => y
  | .split i l r => if x i then read x r else read x l

def trace (x : Nat → Bool) : Tree → List Nat
  | .leaf _ => []
  | .split i l r => i::(if x i then trace x r else trace x l)

theorem identical_queried_path_gives_same_result
    (t : Tree) (x y : Nat → Bool)
    (h : ∀ i∈trace x t, x i=y i) : read x t=read y t := by
  induction t with
  | leaf c => rfl
  | split i l r il ir =>
    have hi := h i (by simp [trace])
    by_cases hv : x i
    · have hy : y i = true := hi ▸ hv
      simp only [read,hv,hy,ite_true]
      apply ir
      intro j hj
      exact h j (by simp [trace,hv,hj])
    · have hy : y i = false := by
        rw [← hi]
        exact Bool.eq_false_iff.mpr hv
      simp only [read, Bool.eq_false_iff.mp hy, hv, ite_false]
      apply il
      intro j hj
      exact h j (by simp [trace,hv,hj])

theorem corrupt_spare_neighbor_requires_original_cell
    (t : Tree) (x y : Nat → Bool) (j : Nat)
    (h : ∀ i, i≠j → x i=y i) (notSame : read x t≠read y t) :
    j∈trace x t := by
  classical
  by_cases hm : j∈trace x t
  · exact hm
  · exfalso
    apply notSame
    apply identical_queried_path_gives_same_result
    intro i hi
    have hd : i≠j := by
      intro eq
      rw [eq] at hi
      exact hm hi
    exact h i hd

end CoherentReadout

#print axioms CoherentReadout.phase_port_identity
#print axioms CoherentReadout.parity_append
#print axioms CoherentReadout.stored_total_recovers_subset
#print axioms CoherentReadout.shorter_side_with_spare
#print axioms CoherentReadout.complementary_plan_achieves_worst
#print axioms CoherentReadout.localized_cost_formula
#print axioms CoherentReadout.opposite_masks_fill_the_width
#print axioms CoherentReadout.full_cube_card
#print axioms CoherentReadout.finite_half_dimension_witnesses
#print axioms CoherentReadout.full_cube_char_orthogonality
#print axioms CoherentReadout.identical_queried_path_gives_same_result
#print axioms CoherentReadout.corrupt_spare_neighbor_requires_original_cell
