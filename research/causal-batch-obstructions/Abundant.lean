import Launch
namespace Reveal
open Finset
variable {J O : Type} [Fintype J] [DecidableEq J]
variable {C S : Book J} {b r : ℕ} {tag : Bool → O}

def Names (C : Book J) (code : Truth J → O) :=
  ∀ x∈C, ∀ y∈C, code x=code y → x=y

/-- A single late symbol separates the entire selected group. The same
tick already traverses up to b physical edges of the chosen walk. -/
theorem late_plan {code : Truth J → O} (names : Names S code) {Q : Board J}
    (cost : Fits S Q (b*(r+1))) : Nonempty (Plan S O b r) := by
  let n := b*(r+1)
  let path := fun w => route Q (ideal w) n
  have good (w : Truth J) (m : w∈S) : Walk Q (ideal w) n (path w) := follows (cost w m)
  have enough : b≤n := by unfold n;rw [Nat.mul_succ];omega
  refine ⟨⟨Q,fun w => path w b,code,code,?_,?_,?_,?_⟩⟩
  · intro w m
    have g := bounded_path (path w) (good w m).step (Nat.zero_le b) enough
    rwa [(good w m).start,Nat.sub_zero] at g
  · intro w m
    have g := bounded_path (path w) (good w m).step enough (le_refl n)
    rw [(good w m).finish] at g
    have eq : n-b=b*r := by unfold n;rw [Nat.mul_succ,Nat.add_sub_cancel]
    rwa [eq] at g
  · intro u m v l e
    rw [names u m v l e]
  · exact fun u m v l e _ => names u m v l e

theorem cuts_local (pos : 0<b) (inj : Function.Injective tag) {code : Truth J → O}
    (names : Names S code) (sub : S⊆C) (live : S.Nonempty) (ok : FreeB C b O)
    (Q : Board J) (r : ℕ) (cost : Fits S Q (b*r)) : width S≤b*r := by
  cases r with
  | zero =>
    rw [Nat.mul_zero] at cost ⊢
    exact (zero_center live cost).le
  | succ r =>
    obtain ⟨p⟩ := late_plan names cost
    exact stop_cost sub live (ok _ _ _ (launch pos inj p C))

theorem abundant (pos : 0<b) (live : C.Nonempty)
    (inj : Function.Injective tag) {code : Truth J → O} (names : Names C code) :
    FreeB C b O ↔ Rounded C b := by
  rw [←rounds pos]
  constructor
  · intro ok S sub ne
    have labels : Names S code := fun _ m _ g => names _ (sub m) _ (sub g)
    exact cuts_local pos inj labels sub ne ok
  exact cuts_safe pos live

theorem unrestricted (pos : 0<b) (live : C.Nonempty) :
    (∀ O : Type, FreeB C b O) ↔ Rounded C b := by
  constructor
  · intro h
    let A := Bool × Truth J
    let t := fun a : Bool => (a,fun _ : J => false)
    let f := fun w : Truth J => (false,w)
    have inj : Function.Injective t := fun _ _ e => congrArg Prod.fst e
    have names : Names C f := fun _ _ _ _ e => congrArg Prod.snd e
    exact (abundant pos live inj names).mp (h A)
  exact fun h _ => cuts_safe pos live ((rounds pos).mpr h)

theorem ample_finite (pos : 0<b) (live : C.Nonempty) [Fintype O]
    (room : max 2 C.card≤Fintype.card O) : FreeB C b O ↔ Rounded C b := by
  obtain ⟨t⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card Bool≤Fintype.card O by rw [Fintype.card_bool];omega)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Actual C)≤Fintype.card O by unfold Actual;rw [Fintype.card_coe];omega)
  let f := Function.extend (@Subtype.val _ (fun w => w∈C)) e (fun _ => t false)
  have g (w : Actual C) : f w.val=e w := Subtype.val_injective.extend_apply _ _ _
  have names : Names C f := by
    intro x hx y hy same
    rw [show f x=e ⟨x,hx⟩ from g ⟨x,hx⟩,show f y=e ⟨y,hy⟩ from g ⟨y,hy⟩] at same
    exact congrArg Subtype.val (e.injective same)
  exact abundant pos live t.injective names

#print axioms late_plan
#print axioms cuts_local
#print axioms abundant
#print axioms unrestricted
#print axioms ample_finite
end Reveal
