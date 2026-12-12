import ProtectedSlots
import Mathlib.Data.Fintype.Sum
namespace Reveal.Acquire
open Finset
open scoped Classical

structure Arena (X A J : Type) where
  goal : X → Truth J
  menu : ℕ → A → Prop
  read : ℕ → A → X → Bool

abbrev Choice (X A : Type) := X → ℕ → Option A

variable {X A J : Type} {E : Arena X A J} {p q : Choice X A}
variable {s i n T R : ℕ} {U : Supply} {S : Finset X}

def charge (a : Option A) : ℕ := if a.isSome then 1 else 0
def permit (E : Arena X A J) (t : ℕ) : Option A → Prop
  | none => True
  | some a => E.menu t a
def value (E : Arena X A J) (t : ℕ) (x : X) : Option A → Bool
  | none => false
  | some a => E.read t a x
def result (E : Arena X A J) (p : Choice X A) (x : X) (i : ℕ) :=
  value E i x (p x i)

def bill (p : Choice X A) (x : X) (s n : ℕ) := ∑ i∈range n,charge (p x (s+i))
def chain (E : Arena X A J) (p : Choice X A) (s n : ℕ) (x y : X) :=
  ∀ i, s≤i → i<s+n → result E p x i=result E p y i

noncomputable def portion (E : Arena X A J) (S : Finset X) :=
  S.image E.goal

noncomputable def induced [Fintype X] (E : Arena X A J) (p : Choice X A) :
    Process (portion E univ) X Bool where
  signal := result E p
  goal := E.goal
  inside x := mem_image.mpr ⟨x,mem_univ _,rfl⟩
  full w m := by obtain ⟨x,_,h⟩ := mem_image.mp m; exact ⟨x,h⟩

noncomputable def fiber (E : Arena X A J) (p : Choice X A) (S : Finset X)
    (s n : ℕ) (x : X) := S.filter (chain E p s n x)

structure Legal (E : Arena X A J) (p : Choice X A) (S : Finset X)
    (s n R : ℕ) : Prop where
  allowed : ∀ x∈S, ∀ i, s≤i → i<s+n → permit E i (p x i)
  causal : ∀ x∈S, ∀ y∈S, ∀ i, i<n → chain E p s i x y → p x (s+i)=p y (s+i)
  reads : ∀ x∈S, bill p x s n≤R

def FixedChoice (p : Choice X A) := ∀ x y t, p x t=p y t

def Dispatch [Fintype X] [Fintype J] [DecidableEq J] (E : Arena X A J)
    (U : Supply) (T R L : ℕ) (p : Choice X A) :=
  Legal E p univ 0 T R ∧ Limited (induced E p) U T L

def Adaptive [Fintype X] [Fintype J] [DecidableEq J] (E : Arena X A J)
    (U : Supply) (T R L : ℕ) :=
  ∃ p, Dispatch E U T R L p

def Prechosen [Fintype X] [Fintype J] [DecidableEq J] (E : Arena X A J)
    (U : Supply) (T R L : ℕ) :=
  ∃ p, FixedChoice p ∧ Dispatch E U T R L p

theorem bill_step (p : Choice X A) (x : X) (s n : ℕ) :
    bill p x s (n+1)=charge (p x s)+bill p x (s+1) n := by
  unfold bill
  rw [sum_range_succ',Nat.add_zero,add_comm]
  congr 1
  exact sum_congr rfl (fun i _ => by rw [show s+(i+1)=s+1+i by omega])

theorem chain_step (E : Arena X A J) (p : Choice X A) (x y : X) (s i : ℕ) :
    chain E p s (i+1) x y ↔ result E p x s=result E p y s ∧
      chain E p (s+1) i x y := by
  constructor
  · intro h
    exact ⟨h s le_rfl (by omega),fun j a b => h j (by omega) (by omega)⟩
  rintro ⟨a,h⟩ j l g
  by_cases e : j=s
  · rwa [e]
  exact h j (by omega) (by omega)

theorem chain_same [Fintype X] (E : Arena X A J) (p : Choice X A) (x y : X) (n : ℕ) :
    chain E p 0 n x y ↔ same (induced E p) n x y :=
  ⟨fun h i le => h i (by omega) (by omega),fun h i _ le => h i (by omega)⟩

theorem in_cell {B : Book J} {O : Type} (P : Process B X O) (x : X) (n : ℕ) (w : Truth J) :
    w∈cell P x n ↔ ∃ y, same P n x y ∧ P.goal y=w := by
  constructor
  · intro h; exact (mem_filter.mp h).2
  rintro ⟨y,e,rfl⟩
  exact mem_filter.mpr ⟨P.inside _,y,e,rfl⟩

theorem in_portion (E : Arena X A J) (S : Finset X) (w : Truth J) :
    w∈portion E S ↔ ∃ y∈S,E.goal y=w := mem_image

theorem root_cell [Fintype X] (E : Arena X A J) (p : Choice X A) (x : X) (n : ℕ) :
    portion E (fiber E p univ 0 n x)=cell (induced E p) x n := by
  ext w
  constructor
  · intro h
    obtain ⟨y,m,rfl⟩ := mem_image.mp h
    exact (in_cell _ _ _ _).mpr ⟨y,(chain_same _ _ _ _ _).mp
      (mem_filter.mp m).2,rfl⟩
  intro h
  obtain ⟨y,e,rfl⟩ := (in_cell _ _ _ _).mp h
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,(chain_same _ _ _ _ _).mpr e⟩,rfl⟩

theorem fixed_legal (fixed : FixedChoice p)
    (allow : ∀ x, ∀ i, i<T → permit E i (p x i))
    (cost : ∀ x, bill p x 0 T≤R) (S : Finset X) :
    Legal E p S 0 T R := by
  exact ⟨fun x _ i _ e => allow x _ (by omega),
    fun x _ y _ _ _ _ => fixed x y _,fun x _ => cost x⟩

theorem compare_answers [Fintype X] (ok : Legal E p univ 0 T R)
    {x y : X} (lt : n≤T)
    (agree : ∀ t, t<n → value E t x (p x t)=value E t y (p x t)) :
    same (induced E p) n x y := by
  induction n with
  | zero => intro t h;omega
  | succ i ih =>
    have old := ih (by omega) (fun t le => agree t (by omega))
    have step := ok.causal x (mem_univ _) y (mem_univ _) i lt
      ((chain_same _ _ _ _ _).mpr old)
    rw [Nat.zero_add] at step
    intro j le
    by_cases e : j=i
    · subst j
      change value E i x (p x i)=value E i y (p y i)
      rw [←step,agree i (by omega)]
    exact old _ (by omega)

#print axioms bill_step
#print axioms chain_step
#print axioms chain_same
#print axioms in_cell
#print axioms in_portion
#print axioms root_cell
#print axioms fixed_legal
#print axioms compare_answers
end Reveal.Acquire
