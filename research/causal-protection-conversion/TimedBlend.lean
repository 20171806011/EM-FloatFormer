import SingleFlash
namespace Reveal
variable {J X O : Type} [Fintype J]
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {S : Book J} {P : Process S X O} {U : Supply}
variable {s t T n i j : ℕ} {a b : J → K}

theorem blend_span (pos : 0<n) (room : gap a b≤(n:K)) (le : i≤j) :
    gap (blend a b n i) (blend a b n j)≤((j-i : ℕ) : K) := by
  induction j,le using Nat.le_induction with
  | base => simp [gap]
  | succ j start ih =>
    have h := blend_cost (b:=1) pos (show gap a b≤((1*n:ℕ):K) by simpa using room) j
    have z := gap_triangle (blend a b n i) (blend a b n j) (blend a b n (j+1))
    rw [show j+1-i=j-i+1 by omega,Nat.cast_add]
    exact z.trans (add_le_add ih h)

def twoLegs (P : Process S X O) (U : Supply) (s T : ℕ) (a : J → K)
    (x : X) (i : ℕ) : J → K :=
  if i≤s then blend 0 a (U s) (U i)
  else blend a (target (P.goal x)) (U T-U s) (U i-U s)

omit [Fintype J] [LinearOrder K] [IsStrictOrderedRing K] in
theorem legs_before (x : X) (le : i≤s) :
    twoLegs P U s T a x i=blend 0 a (U s) (U i) := by
  simp [twoLegs,le]

omit [Fintype J] in
theorem legs_after (x : X) (pos : 0<U s) (later : U s<U T) (le : s≤i) :
    twoLegs P U s T a x i=blend a (target (P.goal x)) (U T-U s) (U i-U s) := by
  by_cases e : i=s
  · subst i
    rw [legs_before _ (le_refl _),blend_end _ _ pos,Nat.sub_self,blend_begin _ _ (by omega)]
  simp [twoLegs,show ¬i≤s by omega]

theorem two_legs_soft (pos : 0<U s) (later : U s<U T) (inside : box a)
    (reach : gap 0 a≤(U s:K))
    (finish : ∀ x, cost a (P.goal x)≤((U T-U s:ℕ):K))
    (known : ∀ i, s<i → ∀ x y, same P i x y → P.goal x=P.goal y) :
    SoftOn P U T (twoLegs P U s T a) := by
  have live : 0<U T-U s := by omega
  have ordered : s<T := by
    by_contra! bad
    have h := U.mono bad
    omega
  constructor
  · intro t x y h
    by_cases le : t≤s
    · rw [legs_before _ le,legs_before _ le]
    simp only [twoLegs,known t (by omega) x y h]
  · intro x
    rw [legs_before _ (Nat.zero_le _),U.zero,blend_begin _ _ pos]
  · intro x i le
    by_cases h : i≤s
    · rw [legs_before _ h]
      exact blend_box pos (fun _ => by simp) inside (U.mono h)
    rw [legs_after _ pos later (by omega)]
    exact blend_box live inside (target_box _) (Nat.sub_le_sub_right (U.mono le) _)
  · intro x i _
    by_cases h : i+1≤s
    · rw [legs_before _ (by omega),legs_before _ h]
      exact blend_span pos reach (U.mono (Nat.le_succ _))
    have le : U s≤U i := U.mono (by omega)
    rw [legs_after _ pos later (by omega),legs_after _ pos later (by omega)]
    have next : U i≤U (i+1) := U.mono (Nat.le_succ _)
    have bill : gap a (target (P.goal x))≤((U T-U s:ℕ):K) := by
      rw [target_gap inside]
      exact finish _
    have z := blend_span live bill (Nat.sub_le_sub_right next (U s))
    rwa [show U (i+1)-U s-(U i-U s)=slots U i by unfold slots;omega] at z
  intro x
  rw [legs_after _ pos later ordered.le,blend_end _ _ live]

#print axioms blend_span
#print axioms legs_before
#print axioms legs_after
#print axioms two_legs_soft
end Reveal
