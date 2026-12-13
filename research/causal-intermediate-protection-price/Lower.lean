import Mathlib.Data.Finset.Max
import Groups
namespace Guard
open Finset
variable {s e T h : ℕ} {P : Policy Bool (Item s)}

def threshold (e s h : ℕ) :=
  max (4*s+2*e-2*min h (e/2)) (2*s+4*e+1)

theorem final_floor (pos : 0<s) (ok : Works e T (world s) P) : 2*s+4*e+1≤T := by
  let t := min T (4*e+1)
  let z : Truth Bool := fun _ => false
  let a := P.reads (stress e z) t
  have size : a true+a false=t := by simpa [a] using ok.polls (stress e z) t
  have small : ∃ i : Bool, a i≤2*e := by
    by_cases q : a true≤2*e
    · exact ⟨true,q⟩
    · exact ⟨false,by unfold t at *;omega⟩
  obtain ⟨i,low⟩ := small
  let v : Truth Bool := fun j => decide (j=i)
  have neq : key z ≠ key v := by cases i <;> simp [key,z,v]
  have eq := same_now ok z v t (by
    intro j h
    have diff : j≠i := by rintro rfl;exact (Nat.not_le_of_lt h) low
    simp [z,v,diff])
  have time : t≤T := min_le_left _ _
  have left := reach ok (stress_ok e z) t time
  have right := reach ok (stress_ok e v) t time
  rw [← eq] at right
  have tri := triangle (target s (key z)) (P.board (stress e z) t) (target s (key v))
  rw [separated _ _ _ neq,symmetry (target _ _) _] at tri
  change t+dist _ (target s (key z))≤T at left
  change t+dist _ (target s (key v))≤T at right
  unfold t at *
  omega

theorem burden (q : Board (Item s)) :
    ∃ g, q.card≤4*(q \ target s g).card := by
  obtain ⟨g,_,greatest⟩ := exists_max_image univ (fun i : Key => (q \ target s i).card)
    univ_nonempty
  have bound := (diverse q).trans (sum_le_sum (s:=univ)
    (g:=fun _ : Key => (q \ target s g).card) greatest)
  refine ⟨g,?_⟩
  simpa [Key] using bound

theorem rounded (e h w x : ℕ) (cap : w≤2*e) (sumBound : w≤4*x) (harm : x≤h) :
    w≤2*x+2*min h (e/2) := by omega

theorem initial_floor (pos : 0<s) (ok : Works e T (world s) P)
    (safe : Protect e T h (world s) P) :
    4*s+2*e-2*min h (e/2)≤T := by
  have last := final_floor pos ok
  have time : 2*e≤T := by omega
  let z : Truth Bool := fun _ => false
  let u := stress e z
  let q := P.board u (2*e)
  have cap : q.card≤2*e := already ok _ _ time
  obtain ⟨g,rate⟩ := burden q
  have same : q=P.board (stress e (reveal g)) (2*e) := by
    refine same_now ok z _ _ ?_
    intro i hi
    have count := ok.polls (stress e z) (2*e)
    rw [Fintype.sum_bool] at count
    cases i <;> omega
  have harm := safe _ _ (stress_ok e (reveal g)) _ time
  have endCost := reach ok (stress_ok e (reveal g)) _ time
  rw [← same,world,key_reveal] at harm endCost
  change (q \ target s g).card≤h at harm
  change 2*e+dist q (target s g)≤T at endCost
  have bound := rounded _ _ _ _ cap rate harm
  have geom := accounting q (target s g)
  rw [target_size] at geom
  omega

theorem necessary (pos : 0<s) (run : Can e T h (world s)) :
    threshold e s h≤T := by
  obtain ⟨_,ok,safe⟩ := run
  exact max_le (initial_floor pos ok safe) (final_floor pos ok)

#print axioms final_floor
#print axioms burden
#print axioms rounded
#print axioms initial_floor
#print axioms necessary
end Guard
