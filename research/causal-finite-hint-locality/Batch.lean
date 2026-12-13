import Two
import Deal
namespace Reveal
open Finset
variable {J X O : Type} [Fintype J] [DecidableEq J]
variable {C : Book J} {P : Process C X O} {T t b : ℕ} {q : Policy X J}
open scoped Classical

/-- Receive the tick's one symbol before the physical board is committed. -/
structure EndB (P : Process C X O) (b T : ℕ) (q : Policy X J) : Prop where
  causal : ∀ t x y, same P t x y → q x t=q y t
  init : ∀ x, q x 0=∅
  speed : ∀ x t, t<T → dist (q x t) (q x (t+1))≤b
  done : ∀ x, q x T=ideal (P.goal x)

def Secure (P : Process C X O) (b T : ℕ) :=
  ∃ q, EndB P b T q ∧ ∀ x t, t≤T → q x t⊆ideal (P.goal x)

def FreeB (C : Book J) (b : ℕ) (O : Type) :=
  ∀ (X : Type) (P : Process C X O) T, (∃ q, EndB P b T q) → Secure P b T

def Adequate (P : Process C X O) (b T : ℕ) :=
  Fintype.card J≤b*T ∧ ∀ x t, t≤T → width (cell P x t)≤b*(T-t)

theorem travel (h : EndB P b T q) (x : X) (a : t≤T) :
    dist (q x t) (ideal (P.goal x))≤b*(T-t) := by
  have path (k : ℕ) (lo : t≤k) (hi : k≤T) : dist (q x t) (q x k)≤b*(k-t) := by
    induction k,lo using Nat.le_induction with
    | base => simp [self_dist]
    | succ i low ih =>
      have s := h.speed x i hi
      have u := ih (by omega)
      have v := triangle (q x t) (q x i) (q x (i+1))
      rw [show i+1-t=i-t+1 by omega,Nat.mul_add,Nat.mul_one]
      omega
  rw [←h.done x]
  exact path T a (le_refl _)

theorem budget (h : EndB P b T q) (x : X) : Fintype.card J≤b*T := by
  simpa [dist,h.init,size] using travel h x (Nat.zero_le _)

def Fits (S : Book J) (Q : Board J) (n : ℕ) := ∀ w∈S, dist Q (ideal w)≤n

theorem one_center (h : EndB P b T q) (x : X) (a : t≤T) :
    Fits (cell P x t) (q x t) (b*(T-t)) := by
  intro w m
  obtain ⟨y,k,rfl⟩ := (mem_filter.mp m).2
  rw [h.causal _ _ _ k]
  exact travel h y a

theorem needed (live : C.Nonempty) (ok : Secure P b T) : Adequate P b T := by
  obtain ⟨q,h,safe⟩ := ok
  obtain ⟨w,m⟩ := live
  obtain ⟨u,_⟩ := P.full w m
  refine ⟨budget h u,?_⟩
  intro x t a
  have inc : q x t⊆flats (cell P x t) := by
    intro p g
    apply (in_flats _ _).mpr
    intro z k
    obtain ⟨y,m0,rfl⟩ := (mem_filter.mp k).2
    rw [h.causal _ _ _ m0] at g
    exact safe y _ a g
  have small := card_le_card inc
  have cost := travel h x a
  have total := accounting (q x t) (ideal (P.goal x))
  rw [size] at total
  unfold width
  omega

/-- The virtual operation with index i belongs to the first physical tick
that has at least i cumulative slots. Index zero denotes the initial board. -/
def tick (b i : ℕ) := (i+b-1)/b

theorem tick_iff (p : 0<b) (i t : ℕ) : tick b i≤t ↔ i≤b*t := by
  rw [tick,←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul p,Nat.succ_mul,Nat.mul_comm t b]
  omega

theorem tick_mono (p : 0<b) {i j : ℕ} (h : i≤j) : tick b i≤tick b j :=
  (tick_iff p _ _).mpr (h.trans ((tick_iff p _ _).mp (le_refl _)))

theorem tick_batch (p : 0<b) (t : ℕ) : tick b (b*t)=t := by
  apply le_antisymm ((tick_iff p _ _).mpr (le_refl _))
  have s := (tick_iff p (b*t) (tick b (b*t))).mp (le_refl _)
  exact Nat.le_of_mul_le_mul_left s p

omit [Fintype J] in
theorem wide_step {u : ℕ → Board J} {n i : ℕ}
    (step : ∀ k, k<n → dist (u k) (u (k+1))≤1)
    (fits : b*(i+1)≤n) : dist (u (b*i)) (u (b*(i+1)))≤b := by
  have g := bounded_path u step (Nat.mul_le_mul_left b (Nat.le_succ i)) fits
  rw [Nat.mul_succ,Nat.add_sub_cancel_left] at g
  rwa [Nat.mul_succ]

#print axioms travel
#print axioms budget
#print axioms one_center
#print axioms needed
#print axioms tick_iff
#print axioms tick_mono
#print axioms tick_batch
#print axioms wide_step
end Reveal
