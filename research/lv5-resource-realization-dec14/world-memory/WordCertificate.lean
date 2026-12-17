import Std
/-! Algebraic certificate spine for finite controlled word equivalence. -/
namespace WorldMemory
set_option maxHeartbeats 3000000

def wordCol {A V : Type} (step : A → V → V) (unit : V) : List A → V
  | [] => unit
  | a::w => step a (wordCol step unit w)

theorem word_invariant {A V : Type} (step : A → V → V) (unit : V)
    (inside : V → Prop) (hu : inside unit)
    (hs : ∀ a v, inside v → inside (step a v)) (w : List A) :
    inside (wordCol step unit w) := by
  induction w with
  | nil => exact hu
  | cons a w ih => exact hs _ _ ih

theorem annihilating_certificate {A V K : Type} (step : A → V → V) (unit : V)
    (inside : V → Prop) (hu : inside unit)
    (hs : ∀ a v, inside v → inside (step a v))
    (contrast : V → K) (zero : K)
    (hh : ∀ v, inside v → contrast v=zero) (w : List A) :
    contrast (wordCol step unit w)=zero :=
  hh _ (word_invariant step unit inside hu hs w)

theorem strict_growth (r : Nat → Nat) (n : Nat) (h0 : 1≤r 0)
    (hs : ∀ k<n, r k<r (k+1)) : n+1≤r n := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    have hn := ih (fun k hk => hs k (by omega))
    have hk := hs n (by omega)
    omega

theorem rank_stabilizes (r : Nat → Nat) (D : Nat)
    (h0 : 1≤r 0) (hcap : ∀ k, r k≤D) (hmon : ∀ k, r k≤r (k+1)) :
    ∃ k<D, r k=r (k+1) := by
  apply Classical.byContradiction
  intro h
  have hg := strict_growth r D h0 (fun k hk => by
    have hn : r k ≠ r (k+1) := fun he => h ⟨k,hk,he⟩
    have hm := hmon k
    omega)
  have hD := hcap D
  omega

def transcriptWeight {A : Type} (f : List A → Nat)
    (policy : List A → Nat) (w : List A) : Nat := policy w * f w

theorem equal_fixed_words_equal_adaptive {A : Type} {f g : List A → Nat}
    (same : ∀ w, f w=g w) (policy : List A → Nat) (w : List A) :
    transcriptWeight f policy w=transcriptWeight g policy w := by
  simp [transcriptWeight,same]

theorem equal_bounded_words_equal_adaptive {A : Type} {f g : List A → Nat}
    (charged : List A → Nat) (B : Nat)
    (same : ∀ w, charged w≤B → f w=g w) (policy : List A → Nat)
    (hs : ∀ w, B<charged w → policy w=0) (w : List A) :
    transcriptWeight f policy w=transcriptWeight g policy w := by
  by_cases h : charged w≤B
  · simp [transcriptWeight,same w h]
  · simp [transcriptWeight,hs w (by omega)]

end WorldMemory
