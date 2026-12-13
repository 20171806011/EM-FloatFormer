import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Max

namespace Revise
open Finset
noncomputable section
variable {d r : ℕ}

abbrev Bits (d : ℕ) := Finset (Fin d)

/-- The terminal verifier may branch after every single raw bit, and may repeat addresses. -/
inductive Tree (d : ℕ)
  | reply (b : Bool)
  | ask (i : Fin d) (zero one : Tree d)

open Tree

def read : Tree d → Bits d → Bool
  | reply b,_ => b
  | ask i l r,X => if i∈X then read r X else read l X

def depth : Tree d → ℕ
  | reply _ => 0
  | ask _ l r => max (depth l) (depth r)+1

def zeroPath : Tree d → Bits d
  | reply _ => ∅
  | ask i l _ => insert i (zeroPath l)

theorem path_bound (q : Tree d) : (zeroPath q).card≤depth q := by
  induction q with
  | reply b => simp [zeroPath,depth]
  | ask i l r ih _ =>
    rw [zeroPath,depth]
    exact (card_insert_le ..).trans (Nat.succ_le_succ (ih.trans (le_max_left ..)))

theorem path_same (q : Tree d) (X : Bits d) (h : ∀ i∈X, i∉zeroPath q) :
    read q X=read q ∅ := by
  induction q with
  | reply b => rfl
  | ask i l r ih _ =>
    have miss : i∉X := fun v => h i v (by simp [zeroPath])
    simpa [read,miss] using ih (fun j p b => h j p (by simp [zeroPath,b]))

def scan (b : Bool) : List (Fin d) → Tree d
  | [] => reply b
  | i::t => ask i (scan b t) (reply true)

theorem depth_scan (b : Bool) (t : List (Fin d)) : depth (scan b t)=t.length := by
  induction t with
  | nil => rfl
  | cons i t ih => simp [scan,depth,ih]

theorem scan_yes (b : Bool) (t : List (Fin d)) (X : Bits d) :
    read (scan b t) X=true ↔ b=true ∨ ∃ i∈t, i∈X := by
  induction t with
  | nil => simp [read,scan]
  | cons i t ih =>
    by_cases u : i∈X
    · exact iff_of_true (by simp [scan,read,u]) (Or.inr ⟨i,List.mem_cons_self,u⟩)
    · simp [scan,read,u,ih]

theorem probe_rest (b : Bool) (P X : Bits d)
    (q : b=true ↔ (Pᶜ ∩ X).Nonempty) :
    read (scan b P.toList) X=true ↔ X.Nonempty := by
  rw [scan_yes,q]
  constructor
  · rintro (⟨i,u⟩|⟨i,_,h⟩)
    · exact ⟨i,(mem_inter.mp u).2⟩
    · exact ⟨i,h⟩
  · rintro ⟨i,h⟩
    by_cases v : i∈P
    · exact Or.inr ⟨i,mem_toList.mpr v,h⟩
    · exact Or.inl ⟨i,mem_inter.mpr ⟨mem_compl.mpr v,h⟩⟩

#print axioms path_bound
#print axioms path_same
#print axioms depth_scan
#print axioms scan_yes
#print axioms probe_rest
end
end Revise
