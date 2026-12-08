import Std

namespace OneRead

def normalized {X : Type} (f : X → Bool) (x₀ : X) (x : X) :=
  f x != f x₀

def fxor {X : Type} (f g : X → Bool) (x : X) := f x != g x

def zero {X : Type} : X → Bool := fun _ => false

def allowed {X I : Type} (r : I → X → Bool) (x₀ : X) (f : X → Bool) :=
  f = zero ∨ ∃ i, f = normalized (r i) x₀

theorem unary_cases (g : Bool → Bool) :
    (∀ b, g b = g false) ∨ (∀ b b', (g b != g b') = (b != b')) := by
  cases h0 : g false <;> cases h1 : g true
  · left; intro b; cases b <;> simp_all
  · right; intro b b'; cases b <;> cases b' <;> simp_all
  · right; intro b b'; cases b <;> cases b' <;> simp_all
  · left; intro b; cases b <;> simp_all

theorem unary_normalized {X : Type} (r : X → Bool) (g : Bool → Bool) (x₀ : X) :
    normalized (fun x => g (r x)) x₀ = zero ∨
    normalized (fun x => g (r x)) x₀ = normalized r x₀ := by
  rcases unary_cases g with h | h
  · left; funext x; simp [normalized, zero, h (r x), h (r x₀)]
  · right; funext x; exact h (r x) (r x₀)

theorem norm_xor {X : Type} (f g : X → Bool) (x₀ : X) :
    normalized (fxor f g) x₀ = fxor (normalized f x₀) (normalized g x₀) := by
  funext x
  change ((f x != g x) != (f x₀ != g x₀)) = ((f x != f x₀) != (g x != g x₀))
  cases f x <;> cases g x <;> cases f x₀ <;> cases g x₀ <;> rfl

theorem zero_xor {X : Type} (f : X → Bool) : fxor zero f = f := by
  funext x; simp [fxor, zero]

theorem xor_zero {X : Type} (f : X → Bool) : fxor f zero = f := by
  funext x; simp [fxor, zero]

theorem pair_closes_signatures {X I : Type} (r : I → X → Bool) (x₀ : X)
    (h : ∀ i j, (∃ b, ∀ x, fxor (r i) (r j) x = b) ∨
      (∃ k, ∃ g : Bool → Bool, fxor (r i) (r j) = (fun x => g (r k x))))
    {f g : X → Bool} (hf : allowed r x₀ f) (hg : allowed r x₀ g) :
    allowed r x₀ (fxor f g) := by
  rcases hf with hf | ⟨i,hi⟩
  · rw [hf, zero_xor]; exact hg
  rcases hg with hg | ⟨j,hj⟩
  · rw [hg, xor_zero]; exact Or.inr ⟨i, hi⟩
  rw [hi,hj,←norm_xor]
  rcases h i j with ⟨b,hb⟩ | ⟨k,g,hg⟩
  · left; funext x; simp [normalized, zero, hb x, hb x₀]
  · rw [hg]
    rcases unary_normalized (r k) g x₀ with hz | hr
    · exact Or.inl hz
    · exact Or.inr ⟨k,hr⟩

def parity {X I : Type} (r : I → X → Bool) : List I → X → Bool
  | [] => zero
  | i :: rest => fxor (r i) (parity r rest)

theorem pair_implies_all {X I : Type} (r : I → X → Bool) (x₀ : X)
    (h : ∀ i j, (∃ b, ∀ x, fxor (r i) (r j) x = b) ∨
      (∃ k, ∃ g : Bool → Bool, fxor (r i) (r j) = (fun x => g (r k x))))
    (q : List I) :
    allowed r x₀ (normalized (parity r q) x₀) := by
  induction q with
  | nil => exact Or.inl rfl
  | cons i q ih =>
    rw [parity, norm_xor]
    exact pair_closes_signatures r x₀ h (Or.inr ⟨i,rfl⟩) ih

theorem recover_from_signature {X : Type} (f r : X → Bool) (x₀ : X)
    (h : normalized f x₀ = normalized r x₀) (x : X) :
    f x = (r x != (f x₀ != r x₀)) := by
  have p := congrFun h x
  unfold normalized at p
  cases a : f x <;> cases b : f x₀ <;> cases c : r x <;> cases d : r x₀ <;> simp [a,b,c,d] at *

theorem recover_constant {X : Type} (f : X → Bool) (x₀ : X)
    (h : normalized f x₀ = zero) (x : X) : f x = f x₀ := by
  have p := congrFun h x
  unfold normalized zero at p
  cases a : f x <;> cases b : f x₀ <;> simp [a,b] at *

theorem pair_implies_all_readable {X I : Type} (r : I → X → Bool) (x₀ : X)
    (h : ∀ i j, (∃ b, ∀ x, fxor (r i) (r j) x = b) ∨
      (∃ k, ∃ g : Bool → Bool, fxor (r i) (r j) = (fun x => g (r k x))))
    (q : List I) :
    (∃ b, ∀ x, parity r q x = b) ∨
    (∃ k, ∃ g : Bool → Bool, parity r q = (fun x => g (r k x))) := by
  rcases pair_implies_all r x₀ h q with hq | ⟨k,hq⟩
  · exact Or.inl ⟨parity r q x₀, recover_constant (parity r q) x₀ hq⟩
  · exact Or.inr ⟨k, (fun y => y != (parity r q x₀ != r k x₀)),
      funext (recover_from_signature (parity r q) (r k) x₀ hq)⟩

def syndrome (q : Nat) : Nat :=
  (List.range 7).foldl (fun acc i => if q.testBit i then acc ^^^ (i+1) else acc) 0

def singleton (s : Nat) : Nat := if s == 0 then 0 else 1 <<< (s-1)

theorem seven_masks_cover :
  (List.range 128).all (fun q => syndrome (q ^^^ singleton (syndrome q)) == 0) = true := by
  decide

theorem seven_kernel_size :
  ((List.range 128).filter (fun q => syndrome q == 0)).length = 16 := by
  decide

def truth3 (q : Nat) : Nat :=
  (List.range 8).foldl (fun a x =>
    if (((List.range 3).filter (fun j => (q &&& x).testBit j)).length % 2) == 1
    then a + (1 <<< x) else a) 0

def good3 (S : Nat) : Bool :=
  [3,5,6].all (fun q =>
    let v := truth3 q &&& S
    v == 0 || v == S || [1,2,4].any (fun e =>
      let w := truth3 e &&& S
      v == w || v == (S ^^^ w)))

set_option maxRecDepth 8192 in
theorem three_cell_bound :
    (List.range 256).all (fun S =>
      !good3 S || decide (((List.range 8).filter (fun x => S.testBit x)).length ≤ 4)) = true := by
  decide

#print axioms unary_cases
#print axioms unary_normalized
#print axioms norm_xor
#print axioms zero_xor
#print axioms xor_zero
#print axioms pair_closes_signatures
#print axioms pair_implies_all
#print axioms recover_from_signature
#print axioms recover_constant
#print axioms pair_implies_all_readable
#print axioms seven_masks_cover
#print axioms seven_kernel_size

#print axioms three_cell_bound

end OneRead
