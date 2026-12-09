import Std
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

namespace PairedTruthAudit

def flipKey (i j x : Nat) : Nat :=
  if x=i then j else if x=j then i else x

theorem flipOutside (i j x : Nat) (hi : x≠i) (hj : x≠j) :
    flipKey i j x=x := by simp [flipKey,hi,hj]

theorem conjugateThreeKeys (i j k x : Nat)
    (hij : i≠j) (hjk : j≠k) (hik : i≠k) :
    flipKey i k x=flipKey i j (flipKey j k (flipKey i j x)) := by
  by_cases hx : x=i
  · subst x
    simp [flipKey,hij,hjk,hik,Ne.symm hij,Ne.symm hjk,Ne.symm hik]
  by_cases hy : x=j
  · subst x
    simp [flipKey,hij,hjk,hik,Ne.symm hij,Ne.symm hjk,Ne.symm hik]
  by_cases hz : x=k
  · subst x
    simp [flipKey,hij,hjk,hik,Ne.symm hij,Ne.symm hjk,Ne.symm hik]
  simp [flipKey,hx,hy,hz]

def swaph (i j : Nat) (s : Nat→Bool) : Nat→Bool :=
  fun x=> s (flipKey i j x)

theorem exactSwapPreservationComposes
    {R : (Nat→Bool)→Prop} {f : (Nat→Bool)→Int}
    (closed : ∀ i j s, R s → R (swaph i j s))
    (i j k : Nat) (hij : i≠j) (hjk : j≠k) (hik : i≠k)
    (ha : ∀ s, R s → f s=f (swaph i j s))
    (hb : ∀ s, R s → f s=f (swaph j k s)) :
    ∀ s, R s → f s=f (swaph i k s) := by
  intro s hs
  calc
    f s = f (swaph i j s) := ha s hs
    _ = f (swaph j k (swaph i j s)) := hb _ (closed i j s hs)
    _ = f (swaph i j (swaph j k (swaph i j s))) :=
      ha _ (closed j k _ (closed i j s hs))
    _ = f (swaph i k s) := by
      congr 1
      funext x
      simp only [swaph]
      rw [conjugateThreeKeys i j k x hij hjk hik]

theorem auditProjectionCannotDetectSwap (A : Nat→Prop) (i j : Nat) (s : Nat→Bool)
    (hi : ¬ A i) (hj : ¬ A j) :
    ∀ x, A x → s x=swaph i j s x := by
  intro x hA
  have hxi : x≠i := by
    intro e
    subst x
    exact hi hA
  have hxj : x≠j := by
    intro e
    subst x
    exact hj hA
  simp [swaph,flipOutside i j x hxi hxj]

/-- A wider ordinary threshold coordinate is relevant when a narrower one is,
    even though its witnessing other bit can differ. -/
theorem highWeightDominatesPivots (a b s t : Int) (hab : a≤b)
    (h : (s<t ∧ t≤s+a) ∨ (s+b<t ∧ t≤s+b+a)) :
    (s<t ∧ t≤s+b) ∨ (s+a<t ∧ t≤s+a+b) := by omega

theorem pairedGainWithAnchoredOffset (s W c : Int) (hc : c=W-9) :
    c+s-(W-s)=2*s-9 := by omega

theorem signWithoutTie (s : Int) :
    (0<2*s-9 ↔ 5≤s) ∧ (2*s-9≠0) := by omega

theorem positivePivotRule (w : Int) (h : w=1 ∨ w=2 ∨ w=4) :
    (0<2*(3+w)-9) ↔ w≠1 := by omega

theorem negativePivotRule (u v : Int)
    (hu : u=1 ∨ u=2 ∨ u=4) (hv : v=1 ∨ v=2 ∨ v=4) :
    (0<2*(u+v)-9) ↔ (u=4 ∨ v=4) := by omega

theorem reserveCompletions (a b p l h : Int)
    (ha : a=2) (hb : b=2) (hp : p=3) (hl : l=1) (hh : h=4) :
    2*(a+b)-9<0 ∧ 0<2*(p+a)-9 ∧ 2*(p+l)-9<0 ∧ 0<2*(h+a)-9 := by omega

def weight (w : Nat) : Nat :=
  (w%2)+2*((w/2)%2)+2*((w/4)%2)+3*((w/8)%2)+4*((w/16)%2)
def pop (w : Nat) : Nat :=
  (w%2)+((w/2)%2)+((w/4)%2)+((w/8)%2)+((w/16)%2)
def observed (x m : Fin 32) : Nat := x.val &&& m.val
def route (x : Nat) : Bool :=
  if (x/8)%2=1 then x%2=0 else (x/16)%2=1

theorem fiveSessionsAdaptiveTwo :
    ∀ x : Fin 32, pop x.val=2 → (route x.val=true ↔ 5≤weight x.val) := by decide

def rivals : List (Nat×Nat) := [(3,10), (3,17), (3,10), (5,17), (3,10), (3,17), (3,10), (0,0), (3,17), (3,17), (3,18), (0,0), (3,17), (0,0), (0,0), (0,0), (3,10), (6,10), (3,10), (0,0), (3,10), (0,0), (0,0), (0,0), (9,10), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]

theorem twoFixedWitnessTable :
    ∀ m : Fin 32, pop m.val≤2 →
      let (x,y) := rivals[m.val]?.getD (0,0)
      x<32 ∧ y<32 ∧ pop x=2 ∧ pop y=2 ∧ (x &&& m.val)=(y &&& m.val) ∧ weight x<5 ∧ 5≤weight y := by
  decide

theorem fiveSessionsAnyFixedTwoFail :
    ∀ m : Fin 32, pop m.val≤2 →
      ∃ x y : Fin 32, pop x.val=2 ∧ pop y.val=2 ∧ observed x m=observed y m ∧
        weight x.val<5 ∧ 5≤weight y.val := by
  intro m hm
  rcases he : rivals[m.val]?.getD (0,0) with ⟨x,y⟩
  have h := twoFixedWitnessTable m hm
  rw [he] at h
  rcases h with ⟨hx,hy,px,py,oe,wx,wy⟩
  exact ⟨⟨x,hx⟩, ⟨y,hy⟩,px,py,oe,wx,wy⟩

theorem fiveSessionsFixedThreeSucceed :
    ∀ x y : Fin 32, pop x.val=2 → pop y.val=2 → observed x 25=observed y 25 →
      (5≤weight x.val ↔ 5≤weight y.val) := by decide

#print axioms flipOutside
#print axioms conjugateThreeKeys
#print axioms exactSwapPreservationComposes
#print axioms auditProjectionCannotDetectSwap
#print axioms highWeightDominatesPivots
#print axioms pairedGainWithAnchoredOffset
#print axioms signWithoutTie
#print axioms positivePivotRule
#print axioms negativePivotRule
#print axioms reserveCompletions
#print axioms fiveSessionsAdaptiveTwo
#print axioms twoFixedWitnessTable
#print axioms fiveSessionsAnyFixedTwoFail
#print axioms fiveSessionsFixedThreeSucceed

end PairedTruthAudit
