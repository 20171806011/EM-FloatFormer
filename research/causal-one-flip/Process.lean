import Fork
namespace FlipBudget

/-- All histories are newest first. The program knows elapsed time. -/
abbrev Word := List Nat
def Legal (d : Nat) : Word → Prop
  | [] => True
  | i::w => Legal d w ∧ i<d

structure Size (d : Nat) : Prop where
  big : 8≤d
  power : ∃ r, d=2^r

variable {d n i j u v : Nat}

theorem xor_closed (p : ∃ r : Nat, d=2^r) (x : u<d) (y : v<d) : u ^^^ v < d := by
  obtain ⟨r,rfl⟩ := p
  exact Nat.xor_lt_two_pow x y

theorem larger (h : Size d) : ∃ t, 4*d=2^t := by
  obtain ⟨r,hr⟩ := h.power
  exact ⟨r+2,by rw [hr,Nat.pow_succ,Nat.pow_succ]; omega⟩

theorem size_of_power (r : Nat) (e : 3≤r) : Size (2^r) :=
  ⟨Nat.pow_le_pow_right (by decide : 0<2) e,⟨r,rfl⟩⟩

def dir (j : Nat) :=
  if j=0 then 0 else if j=1 then 1 else if j=2 then 2 else
  if j=3 then 4 else 8*(j/2-1)+7*(j%2)

theorem dir_zero : dir 0=0 := rfl

theorem dir_bound (h : Size d) (a : i<d) : dir i<4*d := by
  have := h.big
  unfold dir
  repeat' first | split | omega

theorem dir_injective (e : dir i=dir j) : i=j := by
  unfold dir at e
  repeat' first | split at e | omega

def select (t i : Nat) := if t%2=0 then i%4 else i

def Xstep (t x i : Nat) := if t%2=0 then 4*(x/4)+i%4 else 4*i+x%4
def Ystep (t y i : Nat) := y ^^^ dir (select t i)

def X : Word → Nat
  | [] => 0
  | i::w => Xstep w.length (X w) i

def Y : Word → Nat
  | [] => 0
  | i::w => Ystep w.length (Y w) i

theorem select_bound (h : Size d) (a : i<d) (t : Nat) : select t i<d := by
  have := h.big
  unfold select
  split <;> omega

theorem x_bound (h : Size d) {w : Word} (g : Legal d w) : X w<4*d := by
  have := h.big
  induction w with
  | nil => simp only [X]; omega
  | cons i w ih =>
    have a := ih g.1
    have b := g.2
    rw [X]
    unfold Xstep
    split <;> omega

theorem y_bound (h : Size d) {w : Word} (g : Legal d w) : Y w<4*d := by
  induction w with
  | nil => have := h.big; simp only [Y]; omega
  | cons i w ih =>
    exact xor_closed (larger h) (ih g.1) (dir_bound h (select_bound h g.2 _))

/-- Integer weights of the common strictly positive observation law.
Denominator 8*d*d. In particular the two forecasts are on ONE source. -/
def mass (d x y a : Nat) :=
  if a=0 then 8*d+x else if a=1 then 8*d+y else if a=2 then 8*d-x
  else if a=3 then 8*d-y else 8*d

theorem uniform_margin (h : Size d) {w : Word} (g : Legal d w) (a : Nat) :
    4*d < mass d (X w) (Y w) a ∧ mass d (X w) (Y w) a < 12*d := by
  have := x_bound h g
  have := y_bound h g
  unfold mass
  repeat' first | split | omega

def weightSum (d x y : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => weightSum d x y n+mass d x y n

theorem normalized (h : Size d) {w : Word} (g : Legal d w) :
    weightSum d (X w) (Y w) d=8*d*d := by
  have bx := x_bound h g
  have byy := y_bound h g
  have base : weightSum d (X w) (Y w) 4=8*d*4 := by
    simp [weightSum,mass]
    omega
  have t (n : Nat) : weightSum d (X w) (Y w) (4+n)=8*d*(4+n) := by
    induction n with
    | zero => exact base
    | succ n ih =>
      rw [← Nat.add_assoc,weightSum,ih,Nat.mul_add (8*d) (4+n) 1]
      have m : mass d (X w) (Y w) (4+n)=8*d := by unfold mass; repeat' first | split | omega
      rw [m,Nat.mul_one]
  have e := t (d-4)
  have := h.big
  rwa [show 4+(d-4)=d by omega] at e

theorem targets (d : Nat) (w : Word) :
    mass d (X w) (Y w) 0=8*d+X w ∧ mass d (X w) (Y w) 1=8*d+Y w :=
  ⟨rfl,rfl⟩

end FlipBudget

#print axioms FlipBudget.xor_closed
#print axioms FlipBudget.larger
#print axioms FlipBudget.size_of_power
#print axioms FlipBudget.dir_zero
#print axioms FlipBudget.dir_bound
#print axioms FlipBudget.dir_injective
#print axioms FlipBudget.select_bound
#print axioms FlipBudget.x_bound
#print axioms FlipBudget.y_bound
#print axioms FlipBudget.uniform_margin
#print axioms FlipBudget.normalized
#print axioms FlipBudget.targets
