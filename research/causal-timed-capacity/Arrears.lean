import AfterReceipt
namespace Reveal
open Finset
variable {J X O : Type} [Fintype J] [DecidableEq J]
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {S : Book J} {P : Process S X O} {q : X → ℕ → J → K}
variable {U V : Supply} {T t s : ℕ} {a : K}

def pointers (a : K) (q : X → ℕ → J → K) : Policy X J := fun x => want a (q x)

noncomputable def arrears (a : K) (V : Supply) (T : ℕ) (q : X → ℕ → J → K) :=
  behind V (clipAt T (pointers a q))

theorem timed_progress (h : RangeOK a) (ok : SoftOn P U T q) (i : X) (lt : t<T) :
    a*(dist (pointers a q i t) (pointers a q i (t+1)) : K) + debt a (q i) (t+1)
    ≤ debt a (q i) t+slots U t := by
  apply le_trans _ (add_le_add (le_refl _) (ok.speed i t lt))
  rw [pointers,want,want,panel_steps,Nat.cast_sum,mul_sum,debt,debt,gap,
    ←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro j _
  simp only [modes,latch_cost h]
  have e := abs_sub_le (q i (t+1) j) (q i t j) (level a (modes a (q i) t j))
  rw [abs_sub_comm (q i (t+1) j) (q i t j),add_comm |q i t j - q i (t+1) j|] at e
  exact e

theorem front_debt (h : RangeOK a) (ok : SoftOn P U T q) (i : X) (le : t≤T) :
    debt a (q i) t≤(U t:K) := by
  induction t with
  | zero => rw [first_debt h (soft_envelope ok),U.zero,Nat.cast_zero]
  | succ t ih =>
    have m := timed_progress h ok i le
    have last := ih (by omega)
    have a0 : 0≤a := by have := h.1;linarith
    have pos := mul_nonneg a0 (Nat.cast_nonneg (α:=K)
      (dist (pointers a q i t) (pointers a q i (t+1))))
    rw [←add_slots U t,Nat.cast_add]
    linarith

theorem last_catch (h : RangeOK a) (ok : SoftOn P U T q) (V : Supply) (x : X)
    (le : t≤T) :
    ∃ s≤t, arrears a V T q x s=0 ∧
      a*(arrears a V T q x t : K)+debt a (q x) t + a*V t + U s ≤
      debt a (q x) s + a*V s + U t := by
  induction t with
  | zero =>
    have start : arrears a V T q x 0=0 := by
      change dist ∅ (want a (q x) (min 0 T))=0
      rw [Nat.zero_min,want,init_modes h (soft_envelope ok),panel_empty,self_dist]
    exact ⟨0,le_refl _,start,by rw [start,Nat.cast_zero,mul_zero,zero_add]⟩
  | succ t ih =>
    rcases track_progress V (clipAt T (pointers a q)) x t with z|move
    · change arrears a V T q x (t+1)=0 at z
      exact ⟨t+1,le_refl _,z,by rw [z,Nat.cast_zero,mul_zero,zero_add]⟩
    obtain ⟨s,st,hit,last⟩ := ih (by omega)
    refine ⟨s,by omega,hit,?_⟩
    have at0 : clipAt T (pointers a q) x t=pointers a q x t := by
      rw [clipAt,min_eq_left (by omega)]
    have at1 : clipAt T (pointers a q) x (t+1)=pointers a q x (t+1) := by
      rw [clipAt,min_eq_left le]
    rw [at0,at1] at move
    change arrears a V T q x (t+1)+slots V t≤arrears a V T q x t+_ at move
    have pos : 0≤a := by have := h.1;linarith
    have m := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=K) |>.mpr move) pos
    rw [Nat.cast_add,Nat.cast_add] at m
    rw [←add_slots V t,←add_slots U t,Nat.cast_add,Nat.cast_add]
    have bill := timed_progress h ok x le
    linarith

def ProfileFit (a : K) (U V : Supply) (T N m : ℕ) :=
  ∀ s, s<T → min (U s : K) (a*m) + a*V s + U T ≤ (1-a)*m + U s + a*V N

theorem pays (h : RangeOK a) (ok : SoftOn P U T q) (V : Supply) {N : ℕ}
    (endTime : T≤N) (fit : ProfileFit a U V T N (Fintype.card J)) (x : X) :
    arrears a V T q x T+V T≤V N := by
  obtain ⟨s,le,hit,last⟩ := last_catch h ok V x (le_refl T)
  by_cases eq : s=T
  · subst s
    rw [hit,Nat.zero_add]
    exact V.mono endTime
  have hi := le_min (front_debt h ok x le) (bounded_debt h (soft_envelope ok) x le)
  have cap := fit s (by omega)
  rw [last_debt h (soft_envelope ok)] at last
  have pos : 0<a := by have := h.1;linarith
  apply (Nat.cast_le (α:=K)).mp
  rw [Nat.cast_add]
  apply le_of_mul_le_mul_left _ pos
  linarith

theorem profile_transfer (h : RangeOK a) (ok : SoftOn P U T q) {N : ℕ}
    (endTime : T≤N) (fit : ProfileFit a U V T N (Fintype.card J)) :
    ∃ z, EndOn P V N z ∧ StopsReading P T z := by
  apply finish_frozen (q:=pointers a q) _ endTime
  · exact fun _ _ _ e => causal_modes a (soft_envelope ok) e
  · intro x
    rw [pointers,want,last_modes h (soft_envelope ok),panel_goal]
  exact pays h ok V endTime fit

#print axioms timed_progress
#print axioms front_debt
#print axioms last_catch
#print axioms pays
#print axioms profile_transfer
end Reveal
