import Overwrite
namespace Revise
open Finset
noncomputable section
variable {d : ℕ} {U : Type} {F : Driver d U} {S Y : Bits d} {p x y : State d U}

def extra (x : State d U) (Y : Bits d) : State d U := (x.1,x.2∪Y)

theorem extra_step (F : Driver d U) (p : State d U) (i : Fin d) (b : Bool) (h : i∉Y) :
    put F (extra p Y) i b=extra (put F p i b) Y := by
  apply Prod.ext
  · simp [put,extra,h]
  · ext j
    cases b <;> simp [put,extra,write] ; grind

theorem extra_run (F : Driver d U) (p : State d U) (w : Edits d)
    (pass : within S w) (apart : ∀ i∈Y, i∉S) :
    run F (extra p Y) w=extra (run F p w) Y := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨i,b⟩
    have u : i∉Y := fun c => apart i c (pass (i,b) List.mem_cons_self)
    rw [run,extra_step F _ i b u,run]
    exact ih _ (fun z h => pass z (List.mem_cons_of_mem _ h))

theorem transport (a : via F S p x) (apart : ∀ i∈Y, i∉S) :
    via F S (extra p Y) (extra x Y) := by
  obtain ⟨w,m,rfl⟩ := a
  exact ⟨w,m,extra_run _ _ _ m apart⟩

/-- Restoring the raw bits is always possible, not necessarily the auxiliary label. -/
theorem restore_bits (F : Driver d U) (p : State d U) (w : Edits d)
    (pass : within S w) : ∃ u, via F S (run F p w) (u,p.2) := by
  induction w generalizing p with
  | nil => exact ⟨p.1,empty_path _ _ _⟩
  | cons a w ih =>
    rcases a with ⟨i,b⟩
    have v : i∈S := pass (i,b) List.mem_cons_self
    obtain ⟨u,g⟩ := ih (put F p i b) (fun z h => pass z (List.mem_cons_of_mem _ h))
    let q : State d U := (u,(put F p i b).2)
    let old := decide (i∈p.2)
    have same : (put F q i old).2=p.2 := by
      ext j
      by_cases h : i∈p.2 <;> cases b <;> simp [put,q,old,write,h]
    have last := via_one F q i old v
    refine ⟨(put F q i old).1,chain g ?_⟩
    change via F S q _
    rw [←same]
    exact last

def returnable (F : Driver d U) (S : Bits d) (x : State d U) :=
  ∀ y, via F S x y → via F S y x

theorem inherit_return (closed : returnable F S x) (xy : via F S x y) :
    returnable F S y := by
  intro z yz
  exact chain (closed z (chain xy yz)) xy

variable [Fintype U]

theorem recurrent (F : Driver d U) (S : Bits d) (p : State d U) :
    ∃ z, via F S p z ∧ z.2=p.2 ∧ returnable F S z := by
  classical
  let cone (x : State d U) := univ.filter (via F S x)
  have mem (x y : State d U) : y∈cone x ↔ via F S x y := by simp [cone]
  have h : (cone p).Nonempty := ⟨p,(mem _ _).mpr (empty_path ..)⟩
  obtain ⟨x,hx,small⟩ := exists_min_image (cone p) (fun z => (cone z).card) h
  have px := (mem p x).mp hx
  have closed : returnable F S x := by
    intro y xy
    have sub : cone y ⊆ cone x := by
      intro z hz
      exact (mem _ _).mpr (chain xy ((mem _ _).mp hz))
    have same := eq_of_subset_of_card_le sub (small y ((mem _ _).mpr (chain px xy)))
    apply (mem y x).mp
    rw [same]
    exact (mem _ _).mpr (empty_path ..)
  obtain ⟨w,pass,rfl⟩ := px
  obtain ⟨u,back⟩ := restore_bits F p w pass
  exact ⟨(u,p.2),chain ((mem _ _).mp hx) back,rfl,inherit_return closed back⟩

def front (d k : ℕ) := (univ : Bits d).filter (fun i => i.val<k)

theorem front_iff (i : Fin d) (k : ℕ) : i∈front d k ↔ i.val<k := by simp [front]

theorem front_mono {k l : ℕ} (h : k≤l) : front d k ⊆ front d l := by
  intro i hi
  exact (front_iff i _).mpr (lt_of_lt_of_le ((front_iff i _).mp hi) h)

/-- Pick one reachable label simultaneously recurrent under each initial segment.
    No canonical summary or reversible transition was assumed. -/
theorem nested (F : Driver d U) (p : State d U) (k : ℕ) :
    ∃ z, via F (front d k) p z ∧ z.2=p.2 ∧
      ∀ i, i≤k → returnable F (front d i) z := by
  induction k generalizing p with
  | zero =>
    obtain ⟨z,g,l,r⟩ := recurrent F (front d 0) p
    exact ⟨z,g,l,fun i hi => by rw [show i=0 by omega];exact r⟩
  | succ k ih =>
    obtain ⟨y,py,fy,cy⟩ := recurrent F (front d (k+1)) p
    obtain ⟨z,yz,fz,cz⟩ := ih y
    have h := widen yz (front_mono (Nat.le_succ k))
    refine ⟨z,chain py h,fz.trans fy,?_⟩
    intro i hi
    by_cases a : i≤k
    · exact cz i a
    · rw [show i=k+1 by omega];exact inherit_return cy h

theorem common_zero (F : Driver d U) (p : State d U) :
    ∃ u, seen F p (u,∅) ∧ ∀ i, i≤d → returnable F (front d i) (u,∅) := by
  obtain ⟨v,g⟩ := to_empty F p
  obtain ⟨⟨u,B⟩,l,h,q⟩ := nested F (v,∅) d
  change B=∅ at h
  subst B
  exact ⟨u,after g l,q⟩

#print axioms extra_step
#print axioms extra_run
#print axioms transport
#print axioms restore_bits
#print axioms inherit_return
#print axioms recurrent
#print axioms front_iff
#print axioms front_mono
#print axioms nested
#print axioms common_zero
end
end Revise
