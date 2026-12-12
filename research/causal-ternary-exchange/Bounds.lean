import Single
noncomputable section
namespace Tri

-- Tables are proposed lower certificates. No optimiser search is trusted.
def pa : ℕ → ℕ → ℕ
  | 0,m => m
  | 1,m => [0,3,3,3].getD m 0
  | 2,m => [0,3,6,6,6,9,9,9,9,9].getD m 0
  | _,m => [0,3,6,9,9,12,12,12,12,15,18,18,18,21,21,21,24,24,24,24,24,
              27,27,27,27,27,27,27].getD m 0

def pb : ℕ → ℕ → ℕ
  | 0,m => m
  | 1,m => [0,3,3,3].getD m 0
  | 2,m => [0,5,7,8,8,9,9,9,9,9].getD m 0
  | _,m => [0,7,11,14,16,17,18,19,20,21,22,23,24,24,25,25,25,26,26,26,26,
              27,27,27,27,27,27,27].getD m 0

def largest (x y z : ℕ) := max x (max y z)
def prev (n x y z : ℕ) :=
  max (pa n x + pa n y + pa n z) (3*largest x y z)
def nextv (n x y z : ℕ) :=
  max (pb n x) (largest x y z)+max (pb n y) (largest x y z)+max (pb n z) (largest x y z)

abbrev Check (n : ℕ) :=
  ∀ i j k : Fin (3^n+1), pa (n+1) (i.val+j.val+k.val) ≤ prev n i j k ∧
    pb (n+1) (i.val+j.val+k.val) ≤ nextv n i j k

set_option maxHeartbeats 2000000

theorem check_zero : Check 0 := by decide +kernel
theorem check_one : Check 1 := by decide +kernel
theorem check_two : Check 2 := by decide +kernel

variable {n : ℕ}

theorem layer (h : n<3) (x y z : ℕ) (p : x ≤ 3^n) (q : y ≤ 3^n) (r : z ≤ 3^n) :
    pa (n+1) (x+y+z) ≤ prev n x y z ∧ pb (n+1) (x+y+z) ≤ nextv n x y z := by
  have t : Check n := by
    rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl|rfl|rfl
    · exact check_zero
    · exact check_one
    exact check_two
  exact t ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩

theorem lift_pair (K : Letter → Event n)
    (h : ∀ i, pa n (size (K i)) ≤ pre (K i) ∧ pb n (size (K i)) ≤ post (K i)) :
    prev n (size (K .a)) (size (K .b)) (size (K .c)) ≤ pre (.fork K) ∧
    nextv n (size (K .a)) (size (K .b)) (size (K .c)) ≤ post (.fork K) := by
  have x := h .a
  have y := h .b
  have z := h .c
  simp only [pre,post,total,top,prev,nextv,largest]
  omega

theorem three_lower (h : n ≤ 3) (A : Event n) :
    pa n (size A) ≤ pre A ∧ pb n (size A) ≤ post A := by
  induction A with
  | leaf z => exact ⟨le_rfl,le_rfl⟩
  | @fork n K ih =>
    have l := layer (n:=n) (by omega) _ _ _ (size_limit (K .a)) (size_limit (K .b))
        (size_limit (K .c))
    have v := lift_pair K fun i => ih i (by omega)
    exact ⟨l.1.trans v.1,l.2.trans v.2⟩

abbrev Dominated (p q : ℕ) :=
  (42 ≤ p ∧ 63 ≤ q) ∨ (45 ≤ p ∧ 61 ≤ q) ∨ (48 ≤ p ∧ 60 ≤ q)

theorem root_grid : ∀ i j : Fin 28, i.val+j.val ≤ 27 →
    Dominated (prev 3 i j (27-i.val-j.val)) (nextv 3 i j (27-i.val-j.val)) := by
  decide +kernel

theorem frontier (A : Event 4) (e : size A=27) : Dominated (pre A) (post A) := by
  cases A with
  | fork K =>
    rw [size,total] at e
    let x := size (K .a)
    let y := size (K .b)
    have u : x+y+size (K .c)=27 := e
    have z := root_grid ⟨x,by omega⟩ ⟨y,by omega⟩ (by simp only;omega)
    change Dominated (prev 3 x y (27-x-y)) (nextv 3 x y (27-x-y)) at z
    rw [show 27-x-y=size (K .c) by omega] at z
    have k := lift_pair (n:=3) K fun i => three_lower le_rfl (K i)
    unfold Dominated at z ⊢
    unfold x y at z
    omega

end Tri
end

#print axioms Tri.check_zero
#print axioms Tri.check_one
#print axioms Tri.check_two
#print axioms Tri.layer
#print axioms Tri.lift_pair
#print axioms Tri.three_lower
#print axioms Tri.root_grid
#print axioms Tri.frontier
