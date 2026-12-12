import Walk
namespace Guard
open Finset

abbrev Tape (I : Type) := I → ℕ → Bool
abbrev Truth (I : Type) := I → Bool
abbrev Map (I J : Type) := Truth I → Truth J
abbrev Board (J : Type) := Finset (J × Bool)

variable {I J : Type} {e T h : ℕ}

def ideal [Fintype J] [DecidableEq J] (f : Truth J) : Board J :=
  univ.image (fun j => (j,f j))

def faithful (e : ℕ) (z : Truth I) (u : Tape I) :=
  ∀ i, ∃ bad : Finset ℕ, bad.card≤e ∧ ∀ r, r∉bad → u i r=z i

/-- A fixed tape for each truth; the first 2e responses coincide. -/
def stress (e : ℕ) (z : Truth I) : Tape I :=
  fun i r => if 2*e≤r then z i else decide (r<e)

theorem stress_ok (e : ℕ) (z : Truth I) : faithful e z (stress e z) := by
  intro i
  cases h : z i with
  | false =>
    refine ⟨range e,by simp,?_⟩
    intro r m
    simp only [mem_range] at m
    simp [stress,h,m]
  | true =>
    refine ⟨Ico e (2*e),by rw [Nat.card_Ico]; omega,?_⟩
    intro r m
    simp only [mem_Ico] at m
    by_cases k : 2*e≤r
    · simp [stress,k,h]
    · have rle : r<e := by omega
      simp [stress,h,rle]

def vote (e : ℕ) (u : Tape I) : Truth I :=
  fun i => decide (e<((range (2*e+1)).filter (fun r => u i r=true)).card)

theorem early_vote {u v : Tape I} {i : I} (agree : ∀ r, r<2*e+1 → u i r=v i r) :
    vote e u i=vote e v i := by
  have eq : (range (2*e+1)).filter (fun r => u i r=true)=
      (range (2*e+1)).filter (fun r => v i r=true) := by
    apply filter_congr
    intro r m
    rw [agree r (mem_range.mp m)]
  simp only [vote,eq]

theorem vote_correct {z : Truth I} {u : Tape I} (ok : faithful e z u) : vote e u=z := by
  funext i
  obtain ⟨bad,bnd,good⟩ := ok i
  cases hi : z i with
  | false =>
    simp only [vote,decide_eq_false_iff_not,not_lt]
    apply le_trans _ bnd
    apply card_le_card
    intro r h
    by_contra no
    have err := (mem_filter.mp h).2
    rw [good r no,hi] at err
    contradiction
  | true =>
    simp only [vote,decide_eq_true_eq]
    have small : ((range (2*e+1)).filter (fun r => ¬u i r=true)).card ≤ bad.card := by
      apply card_le_card
      intro r h
      by_contra no
      exact (mem_filter.mp h).2 ((good r no).trans hi)
    have total := card_filter_add_card_filter_not (s:=range (2*e+1)) (fun r => u i r=true)
    rw [card_range] at total
    omega

structure Policy (I J : Type) where
  reads : Tape I → ℕ → I → ℕ
  board : Tape I → ℕ → Board J

variable [Fintype I] [Fintype J] [DecidableEq J]

theorem belongs (g : Truth J) (j : J) (b : Bool) :
    (j,b)∈ideal g ↔ g j=b := by simp [ideal]

theorem total_bits (g : Truth J) : (ideal g).card=Fintype.card J := by
  have inj : Function.Injective (fun j => (j,g j)) :=
    fun a b h => congrArg Prod.fst h
  rw [ideal,card_image_of_injective _ inj,card_univ]

/-- Pad idle polls with ignored results. On each tape, monotonicity and
the exact total force one poll per tick. All deployed flips are charged. -/
structure Works (e T : ℕ) (f : Map I J) (P : Policy I J) : Prop where
  polls : ∀ u t, (∑ i, P.reads u t i)=t
  grows : ∀ u t s, t≤s → ∀ i, P.reads u t i ≤ P.reads u s i
  causal : ∀ u v t, (∀ i r, r<P.reads u t i → u i r=v i r) →
    P.reads u (t+1)=P.reads v (t+1) ∧ P.board u t=P.board v t
  init : ∀ u, P.board u 0=∅
  speed : ∀ u t, t<T → dist (P.board u t) (P.board u (t+1))≤1
  finish : ∀ z u, faithful e z u → P.board u T=ideal (f z)

def Protect (e T h : ℕ) (f : Map I J) (P : Policy I J) :=
  ∀ z u, faithful e z u → ∀ t, t≤T → (P.board u t \ ideal (f z)).card ≤ h

def Can (e T h : ℕ) (f : Map I J) :=
  ∃ P, Works e T f P ∧ Protect e T h f P

variable {P : Policy I J} {f : Map I J}

theorem reach (ok : Works e T f P) {z : Truth I} {u : Tape I} (good : faithful e z u)
    (t : ℕ) (a : t≤T) : t+dist (P.board u t) (ideal (f z))≤T := by
  rw [← ok.finish _ _ good]
  have d := bounded_path (P.board u) (ok.speed u) a (le_refl _)
  omega

theorem already (ok : Works e T f P) (u : Tape I) (t : ℕ) (a : t≤T) :
    (P.board u t).card≤t := by
  have g := bounded_path (P.board u) (ok.speed u) (Nat.zero_le t) a
  simpa [ok.init,dist] using g

theorem same_now (ok : Works e T f P) (z v : Truth I) (t : ℕ)
    (shared : ∀ i, 2*e<P.reads (stress e z) t i → z i=v i) :
    P.board (stress e z) t=P.board (stress e v) t := by
  refine (ok.causal _ _ t ?_).2
  intro i r h
  by_cases a : 2*e≤r
  · simp [stress,a,shared i (by omega)]
  · simp [stress,a]

#print axioms stress_ok
#print axioms early_vote
#print axioms vote_correct
#print axioms belongs
#print axioms total_bits
#print axioms reach
#print axioms already
#print axioms same_now
end Guard
