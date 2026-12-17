import Labels
/- Support identification, not merely likelihood concentration:
   every syntactic path through a paid adaptive binary experiment
   remains possible with everywhere-positive responses. -/
namespace RobustRevision
set_option maxHeartbeats 1500000
variable {A W : Type}

inductive Probes (A : Type) where
  | done
  | node (a : A) (negative positive : Probes A)

def validWord : Probes A → List Bool → Prop
  | .done,[] => True
  | .node _ lo _, false::bs => validWord lo bs
  | .node _ _ hi, true::bs => validWord hi bs
  | _,_ => False

def pathWeight (l : W → A → Bool → Rat) (w : W) : Probes A → List Bool → Rat
  | .done,[] => 1
  | .node a lo _, false::bs => l w a false*pathWeight l w lo bs
  | .node a _ hi, true::bs => l w a true*pathWeight l w hi bs
  | _,_ => 0

theorem support_never_shrinks (l : W → A → Bool → Rat) (w : W)
    (hp : ∀ a b, 0<l w a b) (t : Probes A) (history : List Bool)
    (hv : validWord t history) : 0<pathWeight l w t history := by
  induction t generalizing history with
  | done =>
    cases history with
    | nil => simp [pathWeight];grind
    | cons _ _ => contradiction
  | node a low high il ih =>
    cases history with
    | nil => contradiction
    | cons b bs =>
      cases b
      · exact Rat.mul_pos (hp a _) (il bs hv)
      · exact Rat.mul_pos (hp a _) (ih bs hv)

theorem positive_posterior_weight (l : W → A → Bool → Rat) (w : W)
    (hp : ∀ a b, 0<l w a b) (prior : Rat) (hh : 0<prior)
    (t : Probes A) (hist : List Bool) (hv : validWord t hist) :
    0<prior*pathWeight l w t hist := Rat.mul_pos hh (support_never_shrinks l w hp t hist hv)

theorem ambiguity_forces_same (ed : V → V → Prop) (phase : V → Nat)
    (he : ∀ a b, ed a b → phase b≤phase a) (a b : V)
    (h : ed a b ∧ ed b a) : phase a=phase b := by
  have h1 := he a b h.1
  have h2 := he b a h.2
  omega

theorem along_ambiguous (ed : V → V → Prop) (phase : V → Nat)
    (he : ∀ a b, ed a b → phase b≤phase a) (a b : V)
    (h : Walk (fun u v => ed u v ∧ ed v u) a b) : phase a=phase b := by
  induction h with
  | stay _ => rfl
  | go e _ ih => exact (ambiguity_forces_same ed phase he _ _ e).trans ih

end RobustRevision
