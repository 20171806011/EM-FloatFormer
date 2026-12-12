import Milestones
namespace Reveal
open Finset
variable {O : Type} {U V : Supply} {s n T L : ℕ} {tag : Bool → O}

def levelBook (n : ℕ) : Book (Fin n) := {fun _ => true,fun _ => false}

def switchAt (tag : Bool → O) (n s : ℕ) : Process (levelBook n) Bool O where
  goal x _ := x
  signal x t := tag (if t=s then x else false)
  inside x := by cases x <;> simp [levelBook]
  full w m := by
    simp [levelBook] at m
    rcases m with rfl|rfl
    · exact ⟨true,rfl⟩
    exact ⟨false,rfl⟩

theorem switch_upper (inj : Function.Injective tag) (room : U s+n≤U T) :
    Limited (switchAt tag n s) U T L := by
  refine target_stage (s:=s) (h:=n) (empty_stage _ _ _) ?_ ?_ ?_
  · intro t seen x y e
    have eq : x=y := by simpa [switchAt] using inj (e s seen)
    rw [eq]
  · intro x
    simp [dist,size]
  simpa using room

theorem switch_lower (le : s≤T) (ok : Hard (switchAt tag n s) V T) :
    V s+n≤V T := by
  obtain ⟨q,h⟩ := ok
  have shared : same (switchAt tag n s) s true false :=
    fun t l => by simp [switchAt,ne_of_lt l]
  have a := remaining h true le
  have d := remaining h false le
  rw [h.causal _ _ _ shared] at a
  let x := (switchAt tag n s).goal true
  let y := (switchAt tag n s).goal false
  have neq : diff x y=univ := by
    ext i
    simp [in_diff,x,y,switchAt]
  have g := triangle (ideal x) (q false s) (ideal y)
  rw [doubled,neq,card_univ,Fintype.card_fin,symmetry (ideal x) (q false s)] at g
  change dist _ (ideal x)+_≤_ at a
  change dist _ (ideal y)+_≤_ at d
  omega

def HardOrder (U V : Supply) (T : ℕ) (O : Type) :=
  ∀ (J X : Type) [Fintype J] [DecidableEq J] (S : Book J) (P : Process S X O),
    Hard P U T → Hard P V T

def GuardOrder (U V : Supply) (T L : ℕ) (O : Type) :=
  ∀ (J X : Type) [Fintype J] [DecidableEq J] (S : Book J) (P : Process S X O),
    Limited P U T L → Limited P V T L

theorem exact_order (inj : Function.Injective tag) :
    HardOrder U V T O ↔ Covers U V T := by
  constructor
  · intro all s le
    have p := switch_upper (L:=0) (n:=U T-U s) inj
      (show U s+(U T-U s)≤U T by have := U.mono le;omega)
    obtain ⟨q,h,_⟩ := p
    have cap := switch_lower le (all _ _ _ _ ⟨q,h⟩)
    omega
  exact fun c _ _ _ _ _ _ => transfer_hard c

theorem exact_guard_order (inj : Function.Injective tag) :
    GuardOrder U V T L O ↔ Covers U V T := by
  constructor
  · intro all s le
    have p := switch_upper (L:=L) (n:=U T-U s) inj
      (show U s+(U T-U s)≤U T by have := U.mono le;omega)
    obtain ⟨q,h,_⟩ := all _ _ _ _ p
    have cap := switch_lower (tag:=tag) (n:=U T-U s) (V:=V) le ⟨q,h⟩
    omega
  exact fun c _ _ _ _ _ _ => transfer_limited c

theorem every_deadline (inj : Function.Injective tag) :
    (∀ T, HardOrder U V T O) ↔ ∀ t, slots U t≤slots V t := by
  rw [←all_ends]
  exact forall_congr' (fun _ => exact_order inj)

#print axioms switch_upper
#print axioms switch_lower
#print axioms exact_order
#print axioms exact_guard_order
#print axioms every_deadline
end Reveal
