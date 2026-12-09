import Std
namespace SSLConflict
def states : List (Fin 4) := List.finRange 4
def enc (c : Fin 16) (i : Fin 4) : Bool := (c.val / 2^i.val) % 2 == 1
def u (i : Fin 4) : Int := if i.val < 2 then -1 else 1
def v (i : Fin 4) : Int := if i.val % 2 = 0 then -1 else 1
def parity (i : Fin 4) : Int := u i * v i
def cell (c : Fin 16) (b : Bool) : List (Fin 4) :=
  states.filter (fun i => enc c i == b)
def unitCapture (xs : List (Fin 4)) (f : Fin 4 → Int) : Nat :=
  let s := (xs.map f).sum
  3*(s*s).toNat / xs.length
def capture (c : Fin 16) (f : Fin 4 → Int) : Nat :=
  unitCapture (cell c false) f + unitCapture (cell c true) f
def correctCell (xs : List (Fin 4)) (f : Fin 4 → Int) : Nat :=
  max (xs.filter (fun i => f i == 1)).length (xs.filter (fun i => f i == -1)).length
def correct (c : Fin 16) (f : Fin 4 → Int) : Nat :=
  correctCell (cell c false) f + correctCell (cell c true) f
def captureTuple (c : Fin 16) := (capture c u,capture c v,capture c parity)
def correctTuple (c : Fin 16) := (correct c u,correct c v,correct c parity)

def typeOf (c : Fin 16) : Nat :=
  if c.val = 3 ∨ c.val = 12 then 1
  else if c.val = 5 ∨ c.val = 10 then 2
  else if c.val = 6 ∨ c.val = 9 then 3
  else if c.val = 0 ∨ c.val = 15 then 0 else 4

theorem complete_table : ∀ c : Fin 16,
    (captureTuple c,correctTuple c) =
      (match typeOf c with
       | 0 => ((0,0,0),(2,2,2))
       | 1 => ((12,0,0),(4,2,2))
       | 2 => ((0,12,0),(2,4,2))
       | 3 => ((0,0,12),(2,2,4))
       | _ => ((4,4,4),(3,3,3))) := by decide

def gains (a b : Nat) (c : Fin 16) : Nat := a * capture c u + b * capture c v

theorem masked_optimum : ∀ c : Fin 16,
    gains 9 1 c ≤ 108 ∧ (gains 9 1 c = 108 ↔ typeOf c = 1) := by decide
theorem cross_optimum : ∀ c : Fin 16,
    gains 1 9 c ≤ 108 ∧ (gains 1 9 c = 108 ↔ typeOf c = 2) := by decide

theorem task_separation : ∀ c : Fin 16,
    (typeOf c = 1 → correct c v = 2 ∧ correct c parity = 2) ∧
    (typeOf c = 2 → correct c v = 4 ∧ correct c parity = 2) ∧
    (typeOf c = 3 → correct c parity = 4) := by decide

theorem gains_table (a b : Nat) (c : Fin 16) :
    gains a b c =
      (match typeOf c with
       | 0 => 0
       | 1 => a*12
       | 2 => b*12
       | 3 => 0
       | _ => a*4+b*4) := by
  have one : ∀ k : Fin 16, (capture k u,capture k v) =
      (match typeOf k with
       | 0 => (0,0)
       | 1 => (12,0)
       | 2 => (0,12)
       | 3 => (0,0)
       | _ => (4,4)) := by decide
  unfold gains
  have h := one c
  cases hk : typeOf c with
  | zero => simp [hk] at h ⊢; rcases h with ⟨h1,h2⟩; simp [h1,h2]
  | succ k =>
    cases k with
    | zero => simp [hk] at h ⊢; rcases h with ⟨h1,h2⟩; simp [h1,h2]
    | succ k =>
      cases k with
      | zero => simp [hk] at h ⊢; rcases h with ⟨h1,h2⟩; simp [h1,h2]
      | succ k =>
        cases k with
        | zero => simp [hk] at h ⊢; rcases h with ⟨h1,h2⟩; simp [h1,h2]
        | succ k => simp [hk] at h ⊢; rcases h with ⟨h1,h2⟩; simp [h1,h2]

theorem mixed_optimum (a b : Nat) (hpos : 0 < a+b) (c : Fin 16) :
    gains a b c ≤ 12 * max a b ∧
    (gains a b c = 12 * max a b ↔
      (typeOf c = 1 ∧ b ≤ a) ∨ (typeOf c = 2 ∧ a ≤ b)) := by
  rw [gains_table, Nat.mul_comm a 12, Nat.mul_comm b 12,
    Nat.mul_comm a 4, Nat.mul_comm b 4]
  have m1 := Nat.le_max_left a b
  have m2 := Nat.le_max_right a b
  have hm : 0 < max a b := by omega
  cases hk : typeOf c with
  | zero => simp; omega
  | succ k =>
    cases k with
    | zero =>
      simp
      constructor
      · exact Nat.mul_le_mul_left 12 m1
      · constructor
        · intro he
          have h' := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 12) he
          exact h'.symm ▸ m2
        · intro h
          rw [Nat.max_eq_left h]
    | succ k =>
      cases k with
      | zero =>
        simp
        constructor
        · exact Nat.mul_le_mul_left 12 m2
        · constructor
          · intro he
            have h' := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 12) he
            exact h'.symm ▸ m1
          · intro h
            rw [Nat.max_eq_right h]
      | succ k =>
        cases k with
        | zero => simp; omega
        | succ k =>
          simp
          have h4 : 4*a+4*b ≤ 4*max a b + 4*max a b :=
            Nat.add_le_add (Nat.mul_le_mul_left 4 m1) (Nat.mul_le_mul_left 4 m2)
          have h8 : 4*max a b+4*max a b = 8*max a b := by rw [←Nat.add_mul]
          rw [h8] at h4
          have h812 : 8*max a b < 12*max a b :=
            Nat.mul_lt_mul_of_pos_right (by decide : 8 < 12) hm
          have h := Nat.lt_of_le_of_lt h4 h812
          exact ⟨Nat.le_of_lt h,Nat.ne_of_lt h⟩

def voltage (a b : Int) : List (Int × Int) :=
  [(a+b,0),(a,b),(a-b,0),(a,-b)]
def sqnorm (p : Int × Int) := p.1*p.1+p.2*p.2

theorem tone_energy (a b : Int) : ((voltage a b).map sqnorm).sum = 4*(a*a+b*b) := by
  simp [voltage,sqnorm, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
    Int.neg_mul, Int.mul_neg]
  omega

theorem coherent_held : ∀ i : Fin 4,
    ((u i+v i)*(u i+v i) > 0) ↔ parity i = 1 := by decide

theorem parity_robust_optimum :
    (∀ c : Fin 16, min (correct c u) (min (correct c v) (correct c parity)) ≤ 3)
      ∧ (min (correct 1 u) (min (correct 1 v) (correct 1 parity))=3) := by decide

#print axioms complete_table
#print axioms masked_optimum
#print axioms cross_optimum
#print axioms task_separation
#print axioms gains_table
#print axioms mixed_optimum
#print axioms tone_energy
#print axioms coherent_held
#print axioms parity_robust_optimum
end SSLConflict
