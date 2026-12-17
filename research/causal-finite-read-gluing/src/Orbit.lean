import Gluing
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.Defs

/-! An explicit residual family with independently occupied routing colors
and an address vector that can be shifted/complemented with no soundness loss. -/
noncomputable section
namespace OrderedAddress

open CausalGluing

abbrev Obs (G : Type) := G × Bool × Bool
abbrev T (G : Type) (n : ℕ) := Tree (fun _ => Obs G) (fun _ => Bool) (Bool × Bool) n

def shift {G : Type} [Add G] (g : G) (b : Bool) (d : G → Bool) : G → Bool :=
  fun j => d (g+j) ^^ b

def address {G : Type} [Add G] : ∀ n, Bool → (G → Bool) → T G (n+1)
  | 0,z,d => .node z (fun (g,b,y) => .leaf (d g ^^ b,y))
  | n+1,z,d => .node z (fun (g,b,y) => address n y (shift g b d))

theorem identity_rotation {G : Type} [AddGroup G] (d : G → Bool) :
    shift 0 false d=d := by funext i; simp [shift]

theorem address_kind {G : Type} [Add G] (n : ℕ) (z : Bool) (d : G → Bool) :
    kind (address n z d)=z := by cases n <;> rfl

theorem address_child {G : Type} [AddGroup G] (n : ℕ) (z y : Bool) (d : G → Bool) :
    kid (address (n+1) z d) ((0:G),false,y)=address n y d := by
  change address n y (shift 0 false d) = address n y d
  rw [identity_rotation]

theorem readout {G : Type} [Add G] (z b y : Bool) (g : G) (d : G → Bool) :
    kid (address 0 z d) (g,b,y)=Tree.leaf (d g ^^ b,y) := rfl

theorem address_eq_vector {G : Type} [AddGroup G] {n : ℕ} {z z' : Bool} {d d' : G → Bool}
    (h : address n z d=address n z' d') : d=d' := by
  induction n generalizing z z' with
  | zero =>
    funext g
    have H := congrArg (fun r : T G 1 => kid r (g,false,false)) h
    simp only [readout, Bool.xor_false, Tree.leaf.injEq,Prod.mk.injEq, and_true] at H
    exact H
  | succ n ih =>
    have H := congrArg (fun r : T G (n+2) => kid r ((0:G),false,false)) h
    simp only [address_child] at H
    exact ih H

theorem address_injective {G : Type} [AddGroup G] (n : ℕ) :
    Function.Injective (fun b : Bool × (G → Bool) => address n b.1 b.2) := by
  rintro ⟨z,d⟩ ⟨z',d'⟩ h
  have hz := congrArg kind h
  simp only [address_kind] at hz
  exact Prod.ext (show z=z' from hz) (address_eq_vector h)

theorem hard_count {G : Type} [AddGroup G] [Fintype G] {Q : Type} [Fintype Q]
    {n : ℕ} {act : Q → Bool} {z : Bool} {realize : Q → T G (n+1)}
    [Fintype (fiber act z)]
    (fit : ∀ d : G → Bool, ∃ t : Q, act t=z ∧ realize t=address n z d) :
    2^(Fintype.card G) ≤ Fintype.card (fiber act z) := by
  classical
  choose tag htag hreal using fit
  let F (d : G → Bool) : fiber act z := ⟨tag d,htag d⟩
  have hinj : Function.Injective F := by
    intro a b hh
    have he : tag a=tag b := congrArg Subtype.val hh
    have hh' : address n z a=address n z b := by rw [←hreal,←hreal,he]
    exact address_eq_vector hh'
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective F hinj

theorem easy_count {G : Type} [AddGroup G] {Q : Type} [Fintype Q]
    {n : ℕ} {act : Q → Bool} {z : Bool} {realize : Q → T G (n+1)}
    [Fintype (fiber act z)]
    (fit : ∀ b : Bool, ∃ t : Q, act t=z ∧ realize t=address n z (fun _ => b)) :
    2 ≤ Fintype.card (fiber act z) := by
  classical
  choose tag htag hreal using fit
  let F (b : Bool) : fiber act z := ⟨tag b,htag b⟩
  have hinj : Function.Injective F := by
    intro a b hh
    have he : tag a=tag b := congrArg Subtype.val hh
    have hh' : address n z (fun _ : G => a)=address n z (fun _ : G => b) := by
      rw [←hreal,←hreal,he]
    exact congrArg (fun w : G → Bool => w (0:G)) (address_eq_vector hh')
  simpa using Fintype.card_le_of_injective F hinj

theorem final_four {Q : Type} [Fintype Q] (view : Q → Bool × Bool)
    (surj : Function.Surjective view) : 4 ≤ Fintype.card Q := by
  simpa using Fintype.card_le_of_surjective view surj

theorem final_all_vectors {G : Type} [AddGroup G] (z : Bool) (d : G → Bool) :
    ∀ a b, ∃ y, kid (address 0 z d) y = Tree.leaf (a,b) := by
  intro a b
  exact ⟨((0:G),d 0 ^^ a,b),by simp [readout]⟩

def trans {G : Type} [AddGroup G] (g : G) : G ≃ G :=
  ⟨fun h => g+h, fun h => -g+h,
    fun h => by change -g+(g+h)=h; rw [←add_assoc,neg_add_cancel,zero_add],
    fun h => by change g+(-g+h)=h; rw [←add_assoc,add_neg_cancel,zero_add]⟩

def mismatch_equiv {G : Type} [AddGroup G] (g : G) (b : Bool) (d e : G → Bool) :
    {i // shift g b d i ≠ shift g b e i} ≃ {j // d j ≠ e j} :=
  Equiv.subtypeEquiv (trans g) (fun _i => not_congr Bool.xor_left_inj)

theorem distortion_unchanged {G : Type} [AddGroup G] [Fintype G]
    (g : G) (b : Bool) (d e : G → Bool)
    [Fintype {i // shift g b d i ≠ shift g b e i}]
    [Fintype {j // d j ≠ e j}] :
    Fintype.card {i // shift g b d i ≠ shift g b e i} =
      Fintype.card {j // d j ≠ e j} :=
  Fintype.card_congr (mismatch_equiv g b d e)

theorem orbit_composition {G : Type} [AddGroup G] (g h : G) (s t : Bool) (d : G → Bool) :
    shift h t (shift g s d) = shift (g+h) (s ^^ t) d := by
  funext i
  simp [shift,add_assoc]

end OrderedAddress
