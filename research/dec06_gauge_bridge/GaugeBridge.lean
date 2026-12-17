import Std
namespace GaugeBridge

structure GroupOps (G : Type) where
  m : G → G → G
  inv : G → G
  e : G
  assoc : ∀ a b c, m (m a b) c = m a (m b c)
  invMul : ∀ a, m (inv a) a = e
  mulInv : ∀ a, m a (inv a) = e
  oneMul : ∀ a, m e a = a
  mulOne : ∀ a, m a e = a
  invRev : ∀ a b, inv (m a b) = m (inv b) (inv a)
  invInv : ∀ a, inv (inv a) = a

variable {G : Type} (g : GroupOps G)
local infixl:70 " ⋆ " => GroupOps.m g

def ratio (x y : G) : G := x ⋆ g.inv y

theorem recoverX (x y h : G) : ratio g x y ⋆ (y ⋆ h) = x ⋆ h := by
  unfold ratio
  rw [g.assoc x, ← g.assoc (g.inv y), g.invMul, g.oneMul]

theorem recoverY (x y h : G) : g.inv (ratio g x y) ⋆ (x ⋆ h) = y ⋆ h := by
  unfold ratio
  rw [g.invRev, g.invInv, g.assoc y, ← g.assoc (g.inv x), g.invMul, g.oneMul]

theorem cancelGauge (x y h : G) : ratio g (x ⋆ h) (y ⋆ h) = ratio g x y := by
  unfold ratio
  rw [g.invRev, g.assoc x, ← g.assoc h, g.mulInv, g.oneMul]

theorem recoverUnpairedX (x a y h : G) :
    ratio g x a ⋆ (ratio g a y ⋆ (y ⋆ h)) = x ⋆ h := by
  rw [recoverX, recoverX]

theorem recoverUnpairedY (x a y h : G) :
    ratio g y a ⋆ (g.inv (ratio g x a) ⋆ (x ⋆ h)) = y ⋆ h := by
  rw [recoverY, recoverX]

theorem ratiosSameLeft (a b c : G) (h : ratio g a b = ratio g a c) : b = c := by
  have f : g.inv b = g.inv c := by
    have hh := congrArg (g.m (g.inv a)) h
    unfold ratio at hh
    simpa only [← g.assoc (g.inv a), g.invMul, g.oneMul] using hh
  simpa only [g.invInv] using congrArg g.inv f

theorem ratiosSameRight (a b c : G) (h : ratio g a c = ratio g b c) : a = b := by
  have hh := congrArg (fun z => z ⋆ c) h
  unfold ratio at hh
  simpa only [g.assoc, g.invMul, g.mulOne] using hh

theorem twoLinkBudget (e₁ e₂ u : Nat) (h₁ : e₁ ≤ u) (h₂ : e₂ ≤ u) :
    e₁ + e₂ ≤ 2*u := by omega

#print axioms recoverX
#print axioms recoverY
#print axioms cancelGauge
#print axioms recoverUnpairedX
#print axioms recoverUnpairedY
#print axioms ratiosSameLeft
#print axioms ratiosSameRight
#print axioms twoLinkBudget
end GaugeBridge
