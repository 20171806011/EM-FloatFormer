import Cube
namespace Revise
open Finset

/-- Four ordinary groups with two physical slots per group, plus a reserve. -/
abbrev Group := Option (Fin 4)
abbrev Addr := Option (Fin 4 × Bool)
abbrev Raw := Addr → Option Bool
abbrev Facts := Bool × Bool
abbrev Report := Facts × Addr

/-- The first bit is independent of all four occupied rails. -/
def record (x : Five) : Raw
  | none => some x.1
  | some (i,b) => if lane x.2 i=b then some x.1 else none

def group (s : Addr) : Group := s.map Prod.fst

def answers (x : Five) (j : Group) : Facts := (x.1,j.isSome)

def surviving (x : Five) (j : Group) : Addr := j.map fun i => (i,lane x.2 i)

def target (x : Five) (j : Group) : Report := (answers x j,surviving x j)

/-- The auditor sees the original record and the true independent event;
the post-update reader sees neither. -/
def valid (A : Raw) (j : Group) (z : Report) :=
  A z.2=some z.1.1 ∧ group z.2=j ∧ z.1.2=j.isSome

def initial (A : Raw) (z : Report) :=
  A z.2=some z.1.1 ∧ z.1.2=true

def pack (p : Fin 4 → Bool) : Row :=
  Fin.ofNat 16 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0)+
                (if p 2 then 4 else 0)+(if p 3 then 8 else 0))

def recover (A : Raw) : Five :=
  ((A none).getD false,pack fun i => (A (some (i,true))).isSome)

theorem actual_archive : ∀ x, recover (record x)=x := by decide +kernel

theorem accepts (x : Five) (j : Group) (z : Report) :
    valid (record x) j z ↔ z=target x j := by
  rcases z with ⟨⟨s,b⟩,slot⟩
  cases j with
  | none => cases slot <;> simp [valid,target,answers,group,surviving,record,eq_comm]
  | some i =>
    cases slot with
    | none => simp [valid,target,group,surviving]
    | some a =>
      rcases a with ⟨t,o⟩
      by_cases g : t=i
      · subst t
        by_cases k : lane x.2 i=o
        · subst o
          simp [valid,target,answers,group,surviving,record,eq_comm]
        · simp [valid,target,answers,group,surviving,record,k,Ne.symm k]
      · simp [valid,target,answers,group,surviving,g]

theorem five_old (x : Five) :
    ∀ j, record x (surviving x j)=some x.1 ∧ group (surviving x j)=j := by
  intro j
  cases j <;> simp [record,surviving,group]

theorem all_targets (x y : Five) (h : ∀ j, target x j=target y j) : x=y := by
  apply Prod.ext
  · exact congrArg (fun z : Report => z.1.1) (h none)
  · apply all_lanes
    intro i
    have g := congrArg Prod.snd (h (some i))
    simpa [target,surviving] using g

variable {U : Type} {E : Raw → U}

def visible (E : Raw → U) (f : U → Group → Report) :=
  ∀ x j, valid (record x) j (f (E (record x)) j)

def before (E : Raw → U) (D : U → Report) :=
  ∀ x, initial (record x) (D (E (record x)))

def revised (dist : U → U → ℕ) (h : ℕ)
    (E : Raw → U) (step : U → Group → U) (D : U → Report) :=
  ∀ x j, let u := E (record x)
    dist u (step u j)≤h ∧ valid (record x) j (D (step u j))

theorem separates {f : U → Group → Report} (ok : visible E f) :
    Function.Injective (fun x => E (record x)) := by
  intro x y eq
  apply all_targets
  intro j
  exact ((accepts ..).mp (ok x j)).symm.trans
    ((congrArg (fun u => f u j) eq).trans ((accepts ..).mp (ok y j)))

theorem visible_lower [Fintype U] {f : U → Group → Report} (ok : visible E f) :
    32≤Fintype.card U := by
  have count := Fintype.card_le_of_injective _ (separates ok)
  simpa [Five,Row] using count

theorem visible_upper : visible recover target := by
  intro x j
  rw [actual_archive,accepts]

theorem visible_of_revised {dist : U → U → ℕ} {h : ℕ} {T : U → Group → U}
    {D : U → Report} (ok : revised dist h E T D) : visible E (fun u j => D (T u j)) :=
  fun x j => (ok x j).2

#print axioms actual_archive
#print axioms accepts
#print axioms five_old
#print axioms all_targets
#print axioms separates
#print axioms visible_lower
#print axioms visible_upper
#print axioms visible_of_revised
end Revise
