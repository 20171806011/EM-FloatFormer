import Std

/- Exact feasibility of an adaptive binary decision tree; no encoding hypotheses. -/
namespace M6Grader
universe u v
inductive Tree (A : Type u) : Nat → Type u where
  | stop {n} (b : Bool) : Tree A n
  | fork {n} (a : A) (lo hi : Tree A n) : Tree A (n+1)

variable {X : Type v} {A : Type u}
def run (E : X → A → Bool) (x : X) : {n : Nat} → Tree A n → Bool
  | _, .stop b => b
  | _, .fork a lo hi => if E x a then run E x hi else run E x lo

def Hom (q : X → Bool) (S : X → Prop) := ∃ b, ∀ x, S x → q x = b
def Can (E : X → A → Bool) (q : X → Bool) : Nat → (X → Prop) → Prop
  | 0, S => Hom q S
  | n+1, S => Hom q S ∨ ∃ a, Can E q n (fun x => S x ∧ E x a = false) ∧
                               Can E q n (fun x => S x ∧ E x a = true)

theorem grader_exact (E : X → A → Bool) (q : X → Bool) (n : Nat) (S : X → Prop) :
  Can E q n S ↔ ∃ t : Tree A n, ∀ x, S x → q x = run E x t := by
  induction n generalizing S with
  | zero =>
    constructor
    · rintro ⟨b,h⟩; exact ⟨.stop b,h⟩
    · rintro ⟨t,h⟩; cases t with | stop b => exact ⟨b,h⟩
  | succ n ih =>
    constructor
    · intro h
      rcases h with ⟨b,h⟩ | ⟨a,l,r⟩
      · exact ⟨.stop b,h⟩
      · obtain ⟨lo,hl⟩ := (ih _).mp l
        obtain ⟨hi,hr⟩ := (ih _).mp r
        refine ⟨.fork a lo hi, ?_⟩
        intro x xs
        cases e : E x a with
        | false => simpa [run,e] using hl x ⟨xs,e⟩
        | true => simpa [run,e] using hr x ⟨xs,e⟩
    · rintro ⟨t,h⟩
      cases t with
      | stop b => exact Or.inl ⟨b,h⟩
      | fork a lo hi =>
        refine Or.inr ⟨a,(ih _).mpr ⟨lo,?_⟩,(ih _).mpr ⟨hi,?_⟩⟩
        · rintro x ⟨xs,e⟩; simpa [run,e] using h x xs
        · rintro x ⟨xs,e⟩; simpa [run,e] using h x xs

-- Leaf-fiber criterion: if delta-parity is equality of absolute parities,
-- homogeneity is exactly orthogonality to all reference-point differences.
theorem leaf_character (q : X → Bool) (S : X → Prop) (x₀ : X) (h₀ : S x₀)
    (deltaZero : X → X → Prop) (law : ∀ x y, deltaZero x y ↔ q x = q y) :
    Hom q S ↔ ∀ x, S x → deltaZero x x₀ := by
  constructor
  · rintro ⟨b,h⟩ x hx; exact (law x x₀).mpr ((h x hx).trans (h x₀ h₀).symm)
  · intro h; exact ⟨q x₀,fun x hx => (law x x₀).mp (h x hx)⟩

#print axioms grader_exact
#print axioms leaf_character
end M6Grader
