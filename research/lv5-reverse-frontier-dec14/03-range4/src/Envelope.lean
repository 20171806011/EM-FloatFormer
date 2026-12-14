import Lower

namespace RF4
open Width

def linked (u : V) : Prop := u.z1=64*u.k0+u.k1 ∧ u.z2=64*u.k0+u.k2

theorem linkedPlus {u v : V} (hu : linked u) (hv : linked v) : linked (plus u v) := by
  simp only [linked, plus] at *
  constructor <;> omega

theorem linkedCharge (n : Nat) : linked (charge n) := by
  cases n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n =>
    cases n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n =>
      cases n <;> exact ⟨rfl,rfl⟩

theorem linkedPred (f : Digit → V) (hf : ∀ x, linked (f x)) (d' : Digit) :
   linked ((prediction f).read d') := by
   cases d' <;> simp only [prediction,Quad.read] <;> repeat' first | apply linkedPlus | apply hf

theorem linkedSingle (i j : Cut) (r s : Bool) (h : Tail) : linked (single (line i j r s) h) := by
  apply linkedPlus <;> apply linkedPred <;> intro x <;> apply linkedCharge

theorem linkedScore (T : Tree) : linked (score T) := by
  exact linkedPlus (linkedPlus (linkedSingle _ _ _ _ _) (linkedSingle _ _ _ _ _))
                   (linkedPlus (linkedSingle _ _ _ _ _) (linkedSingle _ _ _ _ _))

theorem narrowEither {v : V} (hv : linked v) (h : le specialNarrow v) :
    le (small 0 14 40) v ∨ le (small 1 11 36) v := by
  simp only [linked,le,specialNarrow,small] at *
  by_cases h₀ : v.k0 = 0
  · left
    repeat' first | constructor | omega
  · right
    repeat' first | constructor | omega

theorem wideEither {v : V} (hv : linked v) (h : le specialWide v) :
    le (small 0 10 36) v ∨ le (small 1 10 34) v := by
  simp only [linked,le,specialWide,small] at *
  by_cases h₀ : v.k0 = 0
  · left
    repeat' first | constructor | omega
  · right
    repeat' first | constructor | omega

theorem envelopeLower {keep active : Bool} {K L : Width} {T : Tree} {B : Book}
    (h : fits keep K L active B T) :
    le (candidate keep K L active false) (score T) ∨
    le (candidate keep K L active true) (score T) := by
  have H := lowerVector h
  unfold candidate
  split
  · rename_i hs
    obtain ⟨rfl,rfl,rfl,hk⟩ := hs
    cases K
    · contradiction
    · exact narrowEither (linkedScore T) H
    · exact wideEither (linkedScore T) H
    · exact wideEither (linkedScore T) H
  · exact Or.inl H

end RF4
