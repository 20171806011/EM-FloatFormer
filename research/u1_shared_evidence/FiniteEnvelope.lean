import Std

namespace U1Route
inductive Tree (A : Type) where
  | tip : A → Tree A
  | node : Tree A → Tree A → Tree A

def Has {A : Type} (x : A) : Tree A → Prop
  | .tip y => x = y
  | .node l r => Has x l ∨ Has x r

def peak {A : Type} (pick : A → A → A) : Tree A → A
  | .tip x => x
  | .node l r => pick (peak pick l) (peak pick r)

theorem peak_mem {A : Type} (pick : A → A → A)
    (sel : ∀ x y, pick x y = x ∨ pick x y = y) (t : Tree A) :
    Has (peak pick t) t := by
  induction t with
  | tip x => rfl
  | node l r il ir =>
    change Has (pick (peak pick l) (peak pick r)) l ∨ Has (pick (peak pick l) (peak pick r)) r
    cases sel (peak pick l) (peak pick r) with
    | inl h => exact Or.inl (h.symm ▸ il)
    | inr h => exact Or.inr (h.symm ▸ ir)

theorem peak_upper {A : Type} (rel : A → A → Prop) (pick : A → A → A)
    (refl : ∀ x, rel x x) (trans : ∀ x y z, rel x y → rel y z → rel x z)
    (upL : ∀ x y, rel x (pick x y)) (upR : ∀ x y, rel y (pick x y))
    (t : Tree A) (x : A) (hx : Has x t) : rel x (peak pick t) := by
  induction t with
  | tip y => change x = y at hx; cases hx; exact refl x
  | node l r il ir =>
    change Has x l ∨ Has x r at hx
    cases hx with
    | inl h => exact trans _ _ _ (il h) (upL _ _)
    | inr h => exact trans _ _ _ (ir h) (upR _ _)

#print axioms peak_mem
#print axioms peak_upper
#eval (List.range 37).foldl (fun (a n : Nat) => (a*307+n*n*53+119) % 1000003) 719243
end U1Route
