import Pigeon
namespace FlipBudget

/-- There are exactly b accessible bits. Move zero means no change. -/
abbrev Reg (b : Nat) := Fin b → Bool

variable {b i j : Nat}

def flip (p : Reg b) (i : Nat) : Reg b := fun k => if k.val+1=i then !(p k) else p k

def One (p q : Reg b) := ∃ i, i≤b ∧ q=flip p i

def Sparse (p q : Reg b) :=
  ∀ i j : Fin b, p i≠q i → p j≠q j → i=j

theorem zero_move (p : Reg b) : flip p 0=p := by
  funext i
  simp [flip]

theorem twice (p : Reg b) (i : Nat) : flip (flip p i) i=p := by
  funext k
  unfold flip
  by_cases h : k.val+1=i <;> simp [h]

theorem commute (p : Reg b) (i j : Nat) : flip (flip p i) j=flip (flip p j) i := by
  funext k
  unfold flip
  split <;> split <;> grind

theorem hamming (p q : Reg b) : One p q ↔ Sparse p q := by
  constructor
  · rintro ⟨n,_,rfl⟩ i j a c
    have t : i.val+1=n := by
      by_cases e : i.val+1=n
      · exact e
      · simp [flip,e] at a
    have u : j.val+1=n := by
      by_cases e : j.val+1=n
      · exact e
      · simp [flip,e] at c
    exact Fin.ext (by omega)
  · intro h
    by_cases v : ∃ i, p i≠q i
    · obtain ⟨i,e⟩ := v
      refine ⟨i.val+1,by omega,?_⟩
      funext j
      by_cases a : j=i
      · subst j
        simp [flip]
        cases hp : p i <;> cases hq : q i <;> simp [hp,hq] at e ⊢
      · have u : p j=q j := by
          by_cases d : p j=q j
          · exact d
          · exact False.elim (a (h _ _ d e))
        have z : j.val+1≠i.val+1 := fun e => a (Fin.ext (by omega))
        unfold flip; rw [ite_eq_right z,u]
    · refine ⟨0,Nat.zero_le _,?_⟩
      rw [zero_move]
      funext i
      by_cases e : p i=q i
      · exact e.symm
      · exact False.elim (v ⟨i,e⟩)

/-- Syndrome by folding the column of every live physical bit. -/
def bit (p : Reg b) (i : Nat) := if h : i<b then p ⟨i,h⟩ else false
def partialXor (g : Nat → Nat) (p : Reg b) : Nat → Nat
  | 0 => 0
  | n+1 => partialXor g p n ^^^ (if bit p n then g (n+1) else 0)
def read (g : Nat → Nat) (p : Reg b) := partialXor g p b

theorem changed (p : Reg b) (j : Nat) (h : i<b) :
    bit (flip p j) i = if i+1=j then !(bit p i) else bit p i := by
  simp [bit,h,flip]

theorem xor_cancel (x y : Nat) : x ^^^ (x ^^^ y)=y := by
  rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem partial_update (g : Nat → Nat) (p : Reg b) (i n : Nat) (hn : n≤b) :
    partialXor g (flip p i) n =
      partialXor g p n ^^^ (if 0<i ∧ i≤n then g i else 0) := by
  induction n with
  | zero => simp [partialXor]; omega
  | succ n ih =>
    rw [partialXor,partialXor,ih (by omega),changed p i (by omega)]
    by_cases e : n+1=i
    · subst i
      rw [ite_eq_right (show ¬(0<n+1 ∧ n+1≤n) by omega)]
      cases z : bit p n <;> simp [Nat.xor_assoc]
    · have eq : i≤n+1 ↔ i≤n := by omega
      simp only [ite_eq_right e,eq]
      rw [Nat.xor_assoc,Nat.xor_assoc,Nat.xor_comm (if 0<i ∧ i≤n then g i else 0)]

theorem read_update (g : Nat → Nat) (zero : g 0=0) (p : Reg b) (hi : i≤b) :
    read g (flip p i)=read g p ^^^ g i := by
  unfold read
  rw [partial_update g p i b (Nat.le_refl _)]
  by_cases e : i=0
  · simp [e,zero]
  · rw [ite_eq_left (show 0<i ∧ i≤b by omega)]

def initial (b : Nat) : Reg b := fun _ => false

theorem read_initial (g : Nat → Nat) (b : Nat) : read g (initial b)=0 := by
  suffices h : ∀ n, partialXor g (initial b) n=0 from h b
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [partialXor,ih]
    have h : bit (initial b) n=false := by unfold bit; split <;> rfl
    simp [h]

end FlipBudget

#print axioms FlipBudget.zero_move
#print axioms FlipBudget.twice
#print axioms FlipBudget.commute
#print axioms FlipBudget.hamming
#print axioms FlipBudget.changed
#print axioms FlipBudget.xor_cancel
#print axioms FlipBudget.partial_update
#print axioms FlipBudget.read_update
#print axioms FlipBudget.read_initial
