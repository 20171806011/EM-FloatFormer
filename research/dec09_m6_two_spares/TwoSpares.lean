import Std

namespace TwoSpares

def flipPattern (u v : Bool) : Bool × Bool × Bool := (u,v,u ^^ v)

theorem relation_group_flips_even (u v : Bool) :
    let a := flipPattern u v
    (a.1 ^^ a.2.1 ^^ a.2.2)=false := by
  cases u <;> cases v <;> decide

theorem even_pattern_is_admitted (a b c : Bool) (h : (a ^^ b ^^ c)=false) :
    flipPattern a b=(a,b,c) := by
  cases a <;> cases b <;> cases c <;> simp [flipPattern] at h ⊢

theorem odd_preference_pays_cheapest_one (a b c : Int)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    min (min a b) (min c (a+b+c)) = min a (min b c) := by
  simp only [Int.min_def]
  repeat first | split | omega

theorem even_preference_pays_nothing (a b c : Int)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    min 0 (min (a+b) (min (a+c) (b+c))) = 0 := by
  simp only [Int.min_def]
  repeat first | split | omega

theorem correction_at_most_parity_bonus
    (m d1 d2 d3 f1 f2 f3 p1 p2 p3 : Int)
    (hm : 0≤m) (h1 : m≤d1) (h2 : m≤d2) (h3 : m≤d3)
    (d0 : 0≤f1 ∧ 0≤f2 ∧ 0≤f3)
    (p : 0≤p1 ∧ p1≤1 ∧ 0≤p2 ∧ p2≤1 ∧ 0≤p3 ∧ p3≤1)
    (r1 : f1+f1=d1-p1) (r2 : f2+f2=d2-p2) (r3 : f3+f3=d3-p3) :
    m-(f1+f2+f3) ≤ if p1+p2+p3=3 then 1 else 0 := by
  by_cases ho : p1+p2+p3=3
  · simp [ho]
    omega
  · simp [ho]
    by_cases hz : m=0 <;> omega

def radius (z a b c : Int) : Int :=
    z+a/2+b/2+c/2+(if a%2=1 ∧ b%2=1 ∧ c%2=1 then 1 else 0)

theorem concrete_linear_minimum_two_spares (n z a b c : Int) (hz : 0≤z)
    (habc : z+a+b+c=n+2) :
    (n+1)/2≤radius z a b c := by
  unfold radius
  split <;> omega

theorem systematic_overlap_formula (n x y z : Int) :
    radius (n-x-y-z) (x+1) (y+1) z =
      n-(x+y+z)/2+(if x%2=1 ∧ y%2=1 ∧ z%2=0 then 1 else 0) := by
  unfold radius
  split <;> split <;> omega

theorem two_local_partitions_range (n x y : Int) :
    radius (n-x-y) (x+1) (y+1) 0 = n-x/2-y/2 := by
  unfold radius
  simp
  omega

theorem two_fives_cannot_match_two_balanced_relations :
    radius 0 6 6 0 = 6 ∧ radius 0 6 5 1 = 5 ∧ radius 0 5 7 0 = 5 := by
  decide

theorem residual_read_adversary_adds
    (a b c d stepsA stepsB remainingA remainingB : Nat)
    (ha : a ≤ stepsA + remainingA) (hb : b ≤ stepsB + remainingB)
    (ta : remainingA = 0) (tb : remainingB = 0)
    (hc : c = stepsA + stepsB + d) : a+b+d≤c := by omega

end TwoSpares

#print axioms TwoSpares.relation_group_flips_even
#print axioms TwoSpares.even_pattern_is_admitted
#print axioms TwoSpares.odd_preference_pays_cheapest_one
#print axioms TwoSpares.even_preference_pays_nothing
#print axioms TwoSpares.correction_at_most_parity_bonus
#print axioms TwoSpares.concrete_linear_minimum_two_spares
#print axioms TwoSpares.systematic_overlap_formula
#print axioms TwoSpares.two_local_partitions_range
#print axioms TwoSpares.two_fives_cannot_match_two_balanced_relations
#print axioms TwoSpares.residual_read_adversary_adds
