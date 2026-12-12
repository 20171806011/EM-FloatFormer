import Arrears
namespace Reveal
open Finset
variable {J X O : Type} [Fintype J] [DecidableEq J]
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {S : Book J} {P : Process S X O} {q : X → ℕ → J → K}
variable {U V : Supply} {T N b c m : ℕ} {a : K}

def RateFit (a : K) (U V : Supply) (T N : ℕ) :=
  ∀ s, s<T → a*U T+a*a*V s≤a*a*V N+(1-a)*U s

theorem drop_dimension (h : RangeOK a) (fit : RateFit a U V T N) :
    ProfileFit a U V T N m := by
  intro s lt
  obtain ⟨l,u⟩ := h
  have p : 0<a := by linarith
  have f := fit s lt
  have lo := mul_le_mul_of_nonneg_left (min_le_left (U s : K) (a*m))
    (show 0≤2*a-1 by linarith)
  have hi := mul_le_mul_of_nonneg_left (min_le_right (U s : K) (a*m))
    (show 0≤1-a by linarith)
  apply le_of_mul_le_mul_left _ p
  linarith

theorem rate_transfer (h : RangeOK a) (time : T≤N) (fit : RateFit a U V T N)
    (ok : SoftOn P U T q) : ∃ z, EndOn P V N z ∧ StopsReading P T z :=
  profile_transfer h ok time (drop_dimension h fit)

/-- Slots may move later. With factor two on every suffix the deadline
is unchanged. Any capacity after the deadline is unread. -/
theorem double_suffix (time : T≤N)
    (cap : ∀ s, s<T → 2*U T+V s≤V N+2*U s)
    (ok : SoftOn P U T q) : ∃ z, EndOn P V N z ∧ StopsReading P T z := by
  apply rate_transfer (a:=(1:K)/2) _ time _ ok
  · constructor <;> norm_num
  intro s l
  have g : (2:K)*U T+V s≤V N+2*U s := by exact_mod_cast cap _ l
  linarith

theorem interpolation (h : RangeOK a) (ratio : a*a*c=(1-a)*b)
    (time : T≤N) (enough : a*T≤(1-a)*N)
    (ok : SoftEnd P b T q) : ∃ z, EndB P c N z ∧ StopsReading P T z := by
  have fit : RateFit a (flatSupply b) (flatSupply c) T N := by
    intro s _
    change a*((b*T : ℕ) : K)+a*a*((c*s : ℕ) : K)≤
      a*a*((c*N : ℕ) : K)+(1-a)*((b*s : ℕ) : K)
    push_cast
    have g := mul_le_mul_of_nonneg_left enough (Nat.cast_nonneg (α:=K) b)
    have rs := congrArg (fun u => u*(s:K)) ratio
    have rn := congrArg (fun u => u*(N:K)) ratio
    linarith
  obtain ⟨z,end0,stop⟩ := rate_transfer h time fit (flat_fraction ok)
  exact ⟨z,⟨end0.causal,end0.init,fun x t l => by simpa [flat_slots] using end0.speed x t l,
    end0.done⟩,stop⟩

def Converts (F O : Type) [Field F] [LinearOrder F] (U V : Supply) (T : ℕ) :=
  ∀ (I Y : Type) [Fintype I] [DecidableEq I] (C : Book I) (P : Process C Y O)
    (x : Y → ℕ → I → F), SoftOn P U T x → Hard P V T

theorem conversion_floor {tag : Bool → O} (inj : Function.Injective tag)
    (convert : Converts K O U V T) : Covers U V T := by
  apply (exact_order inj).mp
  rintro I Y fi de C S ⟨x,h⟩
  exact convert I Y C S _ (project_hard (K:=K) h)

theorem doubled_suffices (F O : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (cap : ∀ s, s<T → 2*U T+V s≤V T+2*U s) : Converts F O U V T := by
  intro I X fi de C p x h
  obtain ⟨z,g,_⟩ := double_suffix (le_refl _) cap h
  exact ⟨z,g⟩

theorem flat_speed (F O : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (speed : 2*b≤c) : Converts F O (flatSupply b) (flatSupply c) T := by
  apply doubled_suffices
  intro s lt
  change 2*(b*T)+c*s≤c*T+2*(b*s)
  have g := Nat.mul_le_mul_right (T-s) speed
  rw [Nat.mul_sub,Nat.mul_sub,mul_assoc,mul_assoc] at g
  have monotone := Nat.mul_le_mul_left c lt.le
  omega

#print axioms drop_dimension
#print axioms rate_transfer
#print axioms double_suffix
#print axioms interpolation
#print axioms conversion_floor
#print axioms doubled_suffices
#print axioms flat_speed
end Reveal
