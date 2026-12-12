import Relay
namespace Reveal
open Finset
variable {J X O : Type} [Fintype J] [DecidableEq J]
variable {S : Book J} {P : Process S X O} {U : Supply}
variable {T s L n h : ℕ} {A B : X → Board J}

def KnownAfter (P : Process S X O) (s : ℕ) (A : X → Board J) :=
  ∀ t, s<t → ∀ x y, same P t x y → A x=A y

/-- State at each virtual flip index. Physical commits are sampled only
at U t. All virtual indices through U t already depend on that prefix. -/
structure Built (P : Process S X O) (U : Supply) (L n : ℕ) (A : X → Board J) where
  path : Policy X J
  start : ∀ x, path x 0=∅
  stop : ∀ x i, n≤i → path x i=A x
  causal : ∀ t x y, same P t x y → ∀ i, i≤U t → path x i=path y i
  step : ∀ x i, dist (path x i) (path x (i+1))≤1
  safe : ∀ x i, (path x i \ ideal (P.goal x)).card≤L

def empty_stage (P : Process S X O) (U : Supply) (L : ℕ) :
    Built P U L 0 (fun _ => ∅) where
  path _ _ := ∅
  start _ := rfl
  stop _ _ _ := rfl
  causal _ _ _ _ _ _ := rfl
  step _ _ := by simp [self_dist]
  safe _ _ := by simp

theorem stage (prev : Built P U L n A) (known : KnownAfter P s B)
    (move : ∀ x, dist (A x) (B x)≤h) (safe : ∀ x, (B x \ ideal (P.goal x)).card≤L) :
    Nonempty (Built P U L (max n (U s)+h) B) := by
  let c := max n (U s)
  let next := fun x => route (A x) (B x) h
  have walk (x : X) : Walk (A x) (B x) h (next x) := follows (move x)
  let path := fun x i => if i≤c then prev.path x i else next x (min h (i-c))
  have early (x : X) (i : ℕ) (e : i≤c) : path x i=prev.path x i := by simp [path,e]
  have late (x : X) (i : ℕ) (a : c≤i) : path x i=next x (min h (i-c)) := by
    by_cases e : i=c
    · subst i
      rw [early _ _ (le_refl _),prev.stop _ _ (le_max_left _ _)]
      simp [(walk x).start]
    simp [path,show ¬i≤c by omega]
  refine ⟨⟨path,fun x => (early _ _ (Nat.zero_le _)).trans (prev.start x),?_,?_,?_,?_⟩⟩
  · intro x i le
    change c+h≤i at le
    rw [late _ _ (by omega),min_eq_left (by omega),(walk x).finish]
  · intro t x y same i le
    by_cases e : i≤c
    · rw [early _ _ e,early _ _ e,prev.causal t x y same i le]
    have first := prev.causal t x y same c (by omega)
    rw [prev.stop _ _ (le_max_left _ _),prev.stop _ _ (le_max_left _ _)] at first
    have now : s<t := by
      by_contra! no
      have v := U.mono no
      unfold c at e
      omega
    rw [late _ _ (by omega),late _ _ (by omega)]
    simp only [next,first,known t now x y same]
  · intro x i
    by_cases e : i<c
    · rw [early _ _ e.le,early _ _ e]
      exact prev.step _ _
    rw [late _ _ (by omega),late _ _ (by omega)]
    have bill := bounded_path (next x) (walk x).step
      (show min h (i-c)≤min h (i+1-c) by omega) (min_le_left _ _)
    exact bill.trans (by omega)
  intro x i
  by_cases e : i≤c
  · rw [early _ _ e];exact prev.safe _ _
  rw [late _ _ (by omega)]
  have before := prev.safe x c
  rw [prev.stop _ _ (le_max_left _ _)] at before
  exact ((walk x).guard _ _ (min_le_left _ _)).trans (max_le before (safe _))

theorem finish_build (p : Built P U L n (fun x => ideal (P.goal x)))
    (room : n≤U T) : Limited P U T L := by
  let q := fun x i => p.path x (U i)
  refine ⟨q,?_,fun x t _ => p.safe x _⟩
  constructor
  · exact fun t x y e => p.causal t x y e _ (le_refl _)
  · intro x
    simp [q,U.zero,p.start]
  · intro x t _
    exact bounded_path (p.path x) (fun i _ => p.step _ _) (U.mono (Nat.le_succ t)) (le_refl _)
  exact fun x => p.stop x (U T) room

theorem target_stage (prev : Built P U L n A)
    (known : KnownAfter P s (fun x => ideal (P.goal x)))
    (move : ∀ x, dist (A x) (ideal (P.goal x))≤h)
    (room : max n (U s)+h≤U T) : Limited P U T L := by
  obtain ⟨p⟩ := stage prev known move (by intro x; simp)
  exact finish_build p room

#print axioms stage
#print axioms finish_build
#print axioms target_stage
end Reveal
