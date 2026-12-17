import Std
namespace SelectiveRevision

structure Cert where
  root : Nat → Nat
  tag : Nat → Bool

def pair (c : Cert) (i j : Nat) : Option Bool :=
  if c.root i = c.root j then some (xor (c.tag i) (c.tag j)) else none

def remap (a b r : Nat) : Nat := if r = b then a else r

def join (c : Cert) (u v : Nat) (b : Bool) : Cert :=
  if c.root u = c.root v then c
  else {
    root := fun k => remap (c.root u) (c.root v) (c.root k),
    tag := fun k => if c.root k = c.root v then xor (c.tag k) (xor (xor (c.tag u) (c.tag v)) b)
                    else c.tag k
  }

theorem sharedXorCancels (p q r : Bool) :
    xor (xor p r) (xor q r) = xor p q := by
  cases p <;> cases q <;> cases r <;> decide

theorem preserveOld {c : Cert} {u v i j : Nat} (b : Bool)
    (h : c.root i = c.root j) : pair (join c u v b) i j = pair c i j := by
  by_cases hu : c.root u = c.root v
  · simp [join, hu]
  by_cases hi : c.root i = c.root v
  · have hj : c.root j = c.root v := h.symm.trans hi
    simp only [join, hu, if_false, pair, remap, hi, hj, if_true, sharedXorCancels]
  · have hj : c.root j ≠ c.root v := fun e => hi (h.trans e)
    simp [join, hu, pair, remap, hi, hj, h]

theorem remapNewEq {a b r s : Nat} (hab : a ≠ b) (hrs : r ≠ s) :
    remap a b r = remap a b s ↔ (r = a ∧ s = b) ∨ (r = b ∧ s = a) := by
  by_cases hr : r = b
  · subst r
    have hs : s ≠ b := Ne.symm hrs
    simp [remap, hs, hab, Ne.symm hab, eq_comm]
  · by_cases hs : s = b
    · subst s
      simp [remap, hr, hab, Ne.symm hab]
    · simp [remap, hr, hs, hrs]

theorem newlyLinkedExactlyCross {c : Cert} {u v i j : Nat} (b : Bool)
    (hu : c.root u ≠ c.root v) (hi : c.root i ≠ c.root j) :
    (join c u v b).root i = (join c u v b).root j ↔
      (c.root i = c.root u ∧ c.root j = c.root v) ∨
      (c.root i = c.root v ∧ c.root j = c.root u) := by
  simpa [join, hu] using (remapNewEq hu hi)

theorem learnedParity {c : Cert} {u v i j : Nat} (b : Bool)
    (hu : c.root u ≠ c.root v) (hi : c.root i = c.root u) (hj : c.root j = c.root v) :
    pair (join c u v b) i j = some (xor (c.tag i) (xor (c.tag j) (xor (xor (c.tag u) (c.tag v)) b))) := by
  have hi' : c.root i ≠ c.root v := fun e => hu (hi.symm.trans e)
  simp [join, hu, pair, remap, hi', hi, hj]

def exampleCert (pol : Bool) : Cert :=
  { root := fun k => if k=1 ∨ k=2 then 1 else if k=3 ∨ k=4 then 3 else 0,
    tag := fun k => if k=2 then pol else k=5 }

def marginal (c : Cert) (i : Nat) : Option Bool := pair c 0 i

theorem oldAndNewMarginalsUnchanged :
    (∀ i : Fin 6, marginal (exampleCert true) i.val =
       marginal (join (exampleCert true) 1 3 false) i.val) ∧
    marginal (exampleCert true) 5 = some true ∧
    pair (exampleCert true) 2 4 = none ∧
    pair (join (exampleCert true) 1 3 false) 2 4 = some true := by decide

theorem sameMarginalsDifferentRequiredRevision :
    (∀ i : Fin 6, marginal (exampleCert true) i.val = marginal (exampleCert false) i.val) ∧
    pair (join (exampleCert true) 1 3 false) 2 4 = some true ∧
    pair (join (exampleCert false) 1 3 false) 2 4 = some false := by decide

#print axioms sharedXorCancels
#print axioms preserveOld
#print axioms remapNewEq
#print axioms newlyLinkedExactlyCross
#print axioms learnedParity
#print axioms oldAndNewMarginalsUnchanged
#print axioms sameMarginalsDifferentRequiredRevision

end SelectiveRevision
