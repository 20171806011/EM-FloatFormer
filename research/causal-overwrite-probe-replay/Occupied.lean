import Queries
namespace Revise.Replay
open Finset
noncomputable section
variable {d t r k m : ℕ}

abbrev Level (m : ℕ) := Fin (m+1)

def level (A : Finset (Fin m)) : Level m :=
  ⟨A.card,Nat.lt_succ_of_le (by simpa using card_le_univ A)⟩

def adjust (v : Level m) (old new : Bool) : Level m :=
  ⟨min (v.val-old.toNat+new.toNat) m,Nat.lt_succ_of_le (min_le_right ..)⟩

theorem adjust_point (A B : Finset (Fin m)) (j : Fin m)
    (same : ∀ l, l≠j → (l∈A ↔ l∈B)) :
    adjust (level A) (decide (j∈A)) (decide (j∈B))=level B := by
  have del : A.erase j=B.erase j := by
    ext x
    by_cases e : x=j
    · simp [e]
    · simp [e,same x e]
  have before (D : Finset (Fin m)) : D.card=(D.erase j).card+(decide (j∈D)).toNat := by
    by_cases v : j∈D
    · have c := card_erase_add_one v; simp [v]; omega
    · simp [v]
  have eq : A.card-(decide (j∈A)).toNat+(decide (j∈B)).toNat=B.card := by
    rw [before A,del,Nat.add_sub_cancel]
    exact (before B).symm
  apply Fin.ext
  have small : B.card≤m := by simpa using card_le_univ B
  exact (congrArg (fun a => min a m) eq).trans (min_eq_left small)

theorem adjust_up (v : Level m) (old : Bool) : v≤adjust v old true := by
  change v.val≤min (v.val-old.toNat+1) m
  have x := v.isLt
  cases old <;> simp <;> omega

def active (m k t : ℕ) (X : Bits d) : Finset (Fin m) :=
  univ.filter fun j => (block d k t j.val∩X).Nonempty

theorem active_iff (m k t : ℕ) (X : Bits d) (j : Fin m) :
    j∈active m k t X ↔ (block d k t j.val∩X).Nonempty := by simp [active]

theorem active_hit (full : k≤m*t) (pos : 0<t) (X : Bits d) :
    (active m k t X).Nonempty ↔ (keep d k∩X).Nonempty := by
  constructor
  · rintro ⟨j,u⟩
    obtain ⟨i,a⟩ := (active_iff ..).mp u
    obtain ⟨c,x⟩ := mem_inter.mp a
    exact ⟨i,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,((block_mem ..).mp c).1⟩,x⟩⟩
  · rintro ⟨i,u⟩
    obtain ⟨c,x⟩ := mem_inter.mp u
    have lt := (mem_filter.mp c).2
    let j : Fin m := ⟨i.val/t,(Nat.div_lt_iff_lt_mul pos).mpr (lt_of_lt_of_le lt full)⟩
    exact ⟨j,(active_iff ..).mpr ⟨i,mem_inter.mpr ⟨(block_mem ..).mpr ⟨lt,rfl⟩,x⟩⟩⟩

theorem stable_block (k t j : ℕ) (X : Bits d) (i : Fin d) (b : Bool)
    (miss : i∉block d k t j) :
    block d k t j∩write X i b=block d k t j∩X := by
  ext z
  by_cases e : z=i <;> cases b <;> simp [write,e,miss]

theorem patch_write (k t : ℕ) (X : Bits d) (i : Fin d) (b : Bool) :
    write (patch k t i∩X) i b=patch k t i∩write X i b := by
  ext z
  by_cases e : z=i <;> cases b <;> simp [write,e,patch_here]

def refresh (k : ℕ) (v : Level m) (i : Fin d) (b : Bool) (Y : Bits d) : Level m :=
  if i.val<k then adjust v (decide Y.Nonempty) (decide (write Y i b).Nonempty) else v

theorem refresh_valid (full : k≤m*t) (pos : 0<t) (X : Bits d) (i : Fin d) (b : Bool) :
    refresh k (level (active m k t X)) i b (patch k t i∩X)=
      level (active m k t (write X i b)) := by
  by_cases lt : i.val<k
  · let j : Fin m := ⟨i.val/t,(Nat.div_lt_iff_lt_mul pos).mpr (lt_of_lt_of_le lt full)⟩
    have eq : ∀ l : Fin m, l≠j →
        (l∈active m k t X ↔ l∈active m k t (write X i b)) := by
      intro l ne
      have miss : i∉block d k t l.val := fun g => ne (Fin.ext ((block_mem ..).mp g).2.symm)
      rw [active_iff,active_iff,stable_block _ _ _ _ _ _ miss]
    have h := adjust_point _ _ _ eq
    rw [refresh,ite_eq_left lt,patch_write]
    simpa [active_iff,patch,lt,j] using h
  · have same : active m k t X=active m k t (write X i b) := by
      ext l
      have miss : i∉block d k t l.val := fun g => lt ((block_mem ..).mp g).1
      rw [active_iff,active_iff,stable_block _ _ _ _ _ _ miss]
    rw [refresh,ite_eq_right lt,same]

theorem refresh_rising (k : ℕ) (v : Level m) (i : Fin d) (Y : Bits d) :
    v≤refresh k v i true Y := by
  by_cases lt : i.val<k
  · simpa [refresh,write,lt] using adjust_up v (decide Y.Nonempty)
  · simp [refresh,lt]

#print axioms adjust_point
#print axioms adjust_up
#print axioms active_iff
#print axioms active_hit
#print axioms stable_block
#print axioms patch_write
#print axioms refresh_valid
#print axioms refresh_rising
end
end Revise.Replay
