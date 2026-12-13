import Rotor
namespace Weave
open TapeGap Sum
noncomputable section
variable {V : Type} {k d : ℕ}

def two : Letter ≃ Bool where
  toFun | .C => false | .S => true
  invFun | false => .C | true => .S
  left_inv := by intro x;cases x <;> rfl
  right_inv := by intro x;cases x <;> rfl

instance : Fintype Letter := Fintype.ofEquiv _ two.symm
def Part (k : ℕ) := { x : Word // x.length<k }

def branches : Part (k+1) ≃ Option (Letter × Part k) where
  toFun
    | ⟨[],_⟩ => none
    | ⟨a::v,p⟩ => some (a,⟨v,Nat.lt_of_succ_lt_succ p⟩)
  invFun
    | none => ⟨[],Nat.zero_lt_succ _⟩
    | some (a,x) => ⟨a::x.val,Nat.succ_lt_succ x.property⟩
  left_inv := by rintro ⟨_|⟨a,x⟩,p⟩ <;> rfl
  right_inv := by rintro (_|⟨a,x⟩) <;> rfl

instance empty : IsEmpty (Part 0) := ⟨fun x => Nat.not_lt_zero _ x.property⟩
instance parts (k : ℕ) : Fintype (Part k) := by
  induction k with
  | zero => exact Fintype.ofIsEmpty
  | succ k ih => letI := ih; exact Fintype.ofEquiv _ branches.symm

theorem trie_size (k : ℕ) : Fintype.card (Part k)+1=2^k := by
  induction k with
  | zero => rw [show Fintype.card (Part 0)=0 from Fintype.card_eq_zero_iff.mpr empty]; rfl
  | succ k ih =>
    rw [Fintype.card_congr branches,Fintype.card_option,Fintype.card_prod,
      Fintype.card_congr two,Fintype.card_bool,pow_succ];omega

abbrev Install (k : ℕ) (V : Type) := Part k ⊕ V

def initial (p : 0<k) : Install k V := inl ⟨[],p⟩

def push (load : Word → V) (D : Rule V) : Rule (Install k V)
  | inl v,a => if h : (v.val++[a]).length<k then inl ⟨v.val++[a],h⟩ else inr (load (v.val++[a]))
  | inr z,a => inr (D z a)

def report (o : V → Bool) : Install k V → Bool
  | inl _ => false
  | inr z => o z

theorem partial_read (p : 0<k) (load : Word → V) (D : Rule V) {w : Word} (l : w.length<k) :
    walk (push load D) (initial p) w=inl (⟨w,l⟩ : Part k) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    have l' : w.length<k := by simp at l;omega
    rw [walk_join,ih l']
    change push (k:=k) load D (inl ⟨w,l'⟩) a=_
    simp [push,show w.length+1<k by simpa using l]
    rfl

theorem loaded (p : 0<k) (load : Word → V) (D : Rule V) {w : Word} (l : w.length=k) :
    walk (push load D) (initial p) w=inr (load w) := by
  induction w using List.reverseRecOn with
  | nil => simp at l;omega
  | append_singleton w a _ =>
    have l' : w.length<k := by simp at l;omega
    rw [walk_join,partial_read p load D l']
    change push (k:=k) load D (inl ⟨w,l'⟩) a=_
    simp [push,l]

theorem ordinary (k : ℕ) (load : Word → V) (D : Rule V) (z : V) (y : Word) :
    walk (push (k:=k) load D) (inr z) y=inr (walk D z y) := by
  induction y generalizing z with
  | nil => rfl
  | cons a x ih => exact ih (D z a)

theorem compiled (p : 0<k) (load : Word → V) (D : Rule V) (o : V → Bool) {w : Word}
    (l : w.length=k) (y : Word) :
    report o (walk (push load D) (initial p) (w++y))=o (walk D (load w) y) := by
  rw [walk_join,loaded p load D l,ordinary];rfl

theorem installed (k : ℕ) (U : Type) [Fintype U] (d : ℕ) :
    Fintype.card (Install k (Store U d))=(Fintype.card U)^d+2^k := by
  rw [Fintype.card_sum,store_size]
  have t := trie_size k
  omega

#print axioms trie_size
#print axioms partial_read
#print axioms loaded
#print axioms ordinary
#print axioms compiled
#print axioms installed
end
end Weave
