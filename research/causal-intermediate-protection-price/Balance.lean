import Price
import Mathlib.Data.Fintype.Pi
namespace Guard
open Finset
variable {I J : Type}
def base (I : Type) : Truth I := fun _ => false
def plus (u v : Truth I) : Truth I := fun i => u i ^^ v i

/-- Includes constant offsets; no invertibility or independence of outputs. -/
def Affine (f : Map I J) :=
  ∀ z v j, f (plus z v) j=((f z j) ^^ ((f v j) ^^ f (base I) j))

theorem twice (a b : Truth I) : plus (plus a b) b=a := by
  funext i
  simp [plus]

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def box (e : ℕ) (n : I → ℕ) :=
  univ.filter (fun z : Truth I => ∀ i, 2*e<n i → z i=false)

def holds (f : Map I J) (e : ℕ) (n : I → ℕ) :=
  univ.filter (fun j => ∀ z ∈ box e n, f z j=f (base I) j)

def cell (q : Board J) (j : J) (b : Bool) : ℕ :=
  (if (j,!b)∈q then 1 else 0) + (if (j,b)∈q then 0 else 1)

omit [Fintype J] in
theorem pair_cost (q : Board J) (j : J) (b : Bool) :
    cell q j b+cell q j (!b)=2 := by
  unfold cell
  cases b <;> simp <;> split_ifs <;> decide

theorem sum_cost (q : Board J) (v : Truth J) :
    dist q (ideal v)=∑ j, cell q j (v j) := by
  let f := fun j => (j,v j)
  have inj : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  have eq : ideal v \ q=(univ.filter fun j => f j∉q).image f := by
    ext x
    rw [mem_sdiff,ideal,mem_image,mem_image]
    constructor
    · rintro ⟨⟨j,_,rfl⟩,g⟩
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,g⟩,rfl⟩
    · rintro ⟨j,g,rfl⟩
      exact ⟨⟨j,mem_univ _,rfl⟩,(mem_filter.mp g).2⟩
  rw [dist,count_harm,eq,card_image_of_injective _ inj,card_filter,card_filter]
  simp only [cell,sum_add_distrib,f,ite_not]

variable {e T : ℕ} {n : I → ℕ} {f : Map I J}

omit [Fintype J] [DecidableEq J] in
theorem box_sum {u v : Truth I} (a : u∈box e n) (b : v∈box e n) :
    plus u v∈box e n := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro i h
  simp [plus,(mem_filter.mp a).2 i h,(mem_filter.mp b).2 i h]

omit [DecidableEq J] in
theorem determinate (lin : Affine f) {j : J} (known : j∈holds f e n)
    (u v : Truth I) (matchOn : ∀ i, 2*e<n i → u i=v i) :
    f u j=f v j := by
  have inside : plus u v∈box e n := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro i h
    simp [plus,matchOn i h]
  have eq := (mem_filter.mp known).2 _ inside
  rw [lin] at eq
  cases a : f u j <;> cases b : f v j <;> cases c : f (base I) j <;>
    simp_all only [Bool.false_xor,Bool.true_xor,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,Bool.true_eq_false]

theorem row_average (lin : Affine f) (q : Board J) (j : J)
    (no : j∉holds f e n) :
    ∑ z ∈ box e n, cell q j (f z j)=(box e n).card := by
  have split : ∃ v∈box e n, f v j≠f (base I) j := by
    by_contra! all
    exact no (mem_filter.mpr ⟨mem_univ _,all⟩)
  obtain ⟨v,good,diff⟩ := split
  have flip (z : Truth I) : f (plus z v) j=(!(f z j)) := by
    rw [lin]
    cases a : f v j <;> cases b : f (base I) j <;> simp_all
  have eq : (∑ z ∈ box e n,cell q j (!(f z j))) =
      ∑ z ∈ box e n,cell q j (f z j) := by
    apply sum_bij' (fun z _ => plus z v) (fun z _ => plus z v)
    · exact fun _ b => box_sum b good
    · exact fun _ b => box_sum b good
    · exact fun z _ => twice z v
    · exact fun z _ => twice z v
    · intro z _
      rw [flip]
  have both : (∑ z ∈ box e n, (cell q j (f z j)+cell q j (!(f z j)))) =
      (box e n).card * 2 := by
    simp [pair_cost]
  rw [sum_add_distrib,eq] at both
  omega

theorem many_writes (lin : Affine f) (q : Board J) (t : ℕ)
    (lim : ∀ z∈box e n, t+dist q (ideal (f z))≤T) :
    (univ \ holds f e n).card ≤ T-t := by
  let U := univ \ holds f e n
  have non : (box e n).Nonempty :=
    ⟨base I,mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩⟩
  have h (z : Truth I) (m : z∈box e n) :
      ∑ j∈U, cell q j (f z j) ≤ T-t := by
    have b := lim z m
    rw [sum_cost] at b
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ U)
      (fun _ _ _ => Nat.zero_le _)).trans
    omega
  have bound := sum_le_sum h
  rw [sum_comm] at bound
  have eq : (∑ j∈U, ∑ z∈box e n,cell q j (f z j)) =
      ∑ _j∈U,(box e n).card :=
    sum_congr rfl (fun j m => row_average lin q j (mem_sdiff.mp m).2)
  rw [eq] at bound
  have exactBound : U.card*(box e n).card ≤ (box e n).card*(T-t) := by simpa using bound
  rw [Nat.mul_comm U.card] at exactBound
  exact Nat.le_of_mul_le_mul_left exactBound (card_pos.mpr non)

#print axioms twice
#print axioms pair_cost
#print axioms sum_cost
#print axioms box_sum
#print axioms determinate
#print axioms row_average
#print axioms many_writes
end Guard
