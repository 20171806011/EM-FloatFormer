import Std

namespace PilotRoundTradeoff

def signed (a : Int) (s : Bool) : Int := if s then a else -a
def fits (e v a z : Int) (s : Bool) : Prop := -e ≤ v-(signed a s+z) ∧ v-(signed a s+z) ≤ e

/-- At a strong drive, increasing the common offset cannot create an
upward coordinate flip at a fixed full report. -/
theorem noUpwardFlip (e a v z t : Int) (ha : e<a) (hz : z≤t)
    (h0 : fits e v a z false) (h1 : fits e v a t true) : False := by
  simp only [fits,signed,Bool.false_eq_true,if_false,if_true] at h0 h1
  omega

theorem downwardGap (e a v z t : Int) (h0 : fits e v a z true)
    (h1 : fits e v a t false) : 2*(a-e)≤t-z := by
  simp only [fits,signed,Bool.false_eq_true,if_false,if_true] at h0 h1
  omega

/-- Every pair of successive states spends one gap in the same bounded
offset span. This statement works for a sequence of any length. -/
theorem gapSpan (J : Nat) (z : Nat→Int) (g : Int)
    (h : ∀ i, i<J → g≤z (i+1)-z i) : (J:Int)*g ≤ z J-z 0 := by
  induction J with
  | zero => simp
  | succ J ih =>
    have ha := ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self J)))
    have hb := h J (Nat.lt_succ_self J)
    rw [Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

theorem chainSize (J : Nat) (e a B : Int) (z : Nat→Int)
    (h0 : -B≤z 0) (hJ : z J≤B) (hex : B<(J:Int)*(a-e))
    (h : ∀ i, i<J → 2*(a-e)≤z (i+1)-z i) : False := by
  have hh := gapSpan J z (2*(a-e)) h
  rw [← Int.mul_assoc, Int.mul_comm (J:Int) 2, Int.mul_assoc] at hh
  omega

theorem decodedStrong (e B a z v : Int) (p : Bool) (ha : e+B<a)
    (hz : -B≤z ∧ z≤B) (h : fits e v a z p) :
    (p = true ↔ 0 < v) := by
  cases p <;> simp_all [fits,signed] <;> omega

/-- Zero-based, equally capped blocks; each has at most K positions. -/
theorem blockIndex (i j K : Nat) (Kpos : 0<K) (h : i<j*K) :
    i/K<j ∧ i/K*K≤i ∧ i<(i/K+1)*K := by
  refine ⟨(Nat.div_lt_iff_lt_mul Kpos).mpr h,Nat.div_mul_le_self i K,?_⟩
  exact (Nat.div_lt_iff_lt_mul Kpos).mp (Nat.lt_succ_self (i/K))

theorem sameBlockWidth (i l K : Nat) (Kpos : 0<K) (heq : i/K=l/K) :
    i<l+K ∧ l<i+K := by
  have h0 := Nat.div_mul_le_self i K
  have h1 := Nat.div_mul_le_self l K
  have h2 := (Nat.div_lt_iff_lt_mul Kpos).mp (Nat.lt_succ_self (i/K))
  have h3 := (Nat.div_lt_iff_lt_mul Kpos).mp (Nat.lt_succ_self (l/K))
  rw [Nat.succ_mul] at h2 h3
  rw [←heq] at h1 h3
  omega

/-- The representative at an index boundary is precisely a block
comparison, not a promise that physical amplitudes are monotone. -/
theorem boundarySign (p : Nat→Bool) (m : Nat)
    (mono : ∀ i j, i≤j → p j=true → p i=true)
    (left : p m=true) (right : p (m+1)=false) (i : Nat) :
    p i=true ↔ i≤m := by
  constructor
  · intro h
    apply Classical.byContradiction; intro bad
    have hh := mono (m+1) i (by omega) h
    simp [right] at hh
  · intro h; exact mono i m h left

/-- An explicit representative exists between distinct bit vectors. -/
theorem differsSomewhere {α : Type} (f g : α→Bool) (h : f ≠ g) :
    ∃ i, f i≠g i := by
  apply Classical.byContradiction
  intro hn
  apply h; funext i
  apply Classical.byContradiction
  intro hne; exact hn ⟨i,hne⟩

/-- At a bounded-bias branch, centers across flips in a singleton-flip
chain have overlapping closed balls.  Adjacent and nonadjacent worlds
use the same lower bound on offset increase across the flip. -/
theorem crossingCenters (e a z t C : Int) (ha : e<a) (hc : C≤e)
    (hspan : 0≤t-z ∧ t-z≤2*C) (hflip : 2*(a-e)≤t-z) :
    -2*e≤(a+z)-(-a+t) ∧ (a+z)-(-a+t)≤2*e := by omega

theorem constantCenters (e a z t C : Int) (hc : C≤e)
    (hspan : 0≤t-z ∧ t-z≤2*C) (p : Bool) :
    -2*e≤(signed a p+z)-(signed a p+t) ∧ (signed a p+z)-(signed a p+t)≤2*e := by
  omega

theorem weakCube (e a C z : Int) (ha : 0≤a ∧ a≤e-C)
    (hz : -C≤z ∧ z≤C) (p : Bool) : fits e 0 a z p := by
  cases p <;> simp [fits,signed] <;> omega

theorem fixedAxis (e a C z : Int) (hc : C≤e) (hz : -C≤z ∧ z≤C) (p : Bool) :
    fits e (signed a p) a z p := by unfold fits; omega

/-- Hard-budget ledger for the alternate transcript. normalize η=e;
R is the original surplus, h is the count of weak heavy axes that
are frozen for free, D is the spend on future strong chain probes. -/
theorem redoLedger (e n P q h m R D U W : Int)
    (dims : n=P+q+h+m) (paid : (P+q)*e≤U) (future : m*e+D≤W)
    (budget : U+W≤n*e+R) (heavy : h*e≤2*R) : D≤3*R := by
  rw [dims] at budget
  simp only [Int.add_mul] at *
  omega

/-- Zero-offset reference path already spends η once on every axis, so
the extra drive on the q axes cannot exceed the total surplus. -/
theorem firstExcessLedger (e n q over weak remaining total R : Int)
    (hpaid : (n-q)*e≤remaining)
    (hcost : q*e+over+weak+remaining≤total)
    (hbudget : total≤n*e+R) : over+weak≤R := by
  simp only [Int.sub_mul] at *
  omega

def growth : List Nat → Nat
  | [] => 1
  | k::ks => (k+1)*growth ks

/-- If the adversary retains the largest contiguous block each round,
these premises exactly encode the integral one-step shrink bounds. -/
def Shrinks : Nat → List Nat → Prop
  | n, [] => n≤1
  | n, k::ks => ∃ m, n≤(k+1)*m ∧ Shrinks m ks

theorem adversaryGrowth (k : List Nat) (L : Nat) (h : Shrinks L k) :
    L≤growth k := by
  induction k generalizing L with
  | nil => exact h
  | cons k ks ih =>
    obtain ⟨m,h1,h2⟩ := h
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (ih m h2))

theorem growthBudget (ks : List Nat) (p : Nat) (h : ks.sum≤p) :
    growth ks ≤ (p+1)^ks.length := by
  induction ks with
  | nil => simp [growth]
  | cons k ks ih =>
    simp only [List.sum_cons] at h
    simp only [growth,List.length_cons,Nat.pow_succ]
    rw [Nat.mul_comm ((p+1)^ks.length) (p+1)]
    exact Nat.mul_le_mul (by omega) (ih (by omega))

theorem onePlusLeTwoPow (k : Nat) : k+1≤2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    have h := Nat.mul_le_mul_right 2 ih
    omega

theorem growthBinary (ks : List Nat) : growth ks ≤ 2^ks.sum := by
  induction ks with
  | nil => simp [growth]
  | cons k ks ih =>
    simp only [growth,List.sum_cons,Nat.pow_add]
    exact Nat.mul_le_mul (onePlusLeTwoPow k) ih

end PilotRoundTradeoff
#print axioms PilotRoundTradeoff.noUpwardFlip
#print axioms PilotRoundTradeoff.downwardGap
#print axioms PilotRoundTradeoff.gapSpan
#print axioms PilotRoundTradeoff.chainSize
#print axioms PilotRoundTradeoff.decodedStrong
#print axioms PilotRoundTradeoff.blockIndex
#print axioms PilotRoundTradeoff.sameBlockWidth
#print axioms PilotRoundTradeoff.boundarySign
#print axioms PilotRoundTradeoff.differsSomewhere
#print axioms PilotRoundTradeoff.crossingCenters
#print axioms PilotRoundTradeoff.constantCenters
#print axioms PilotRoundTradeoff.weakCube
#print axioms PilotRoundTradeoff.fixedAxis
#print axioms PilotRoundTradeoff.redoLedger
#print axioms PilotRoundTradeoff.firstExcessLedger
#print axioms PilotRoundTradeoff.adversaryGrowth
#print axioms PilotRoundTradeoff.growthBudget
#print axioms PilotRoundTradeoff.onePlusLeTwoPow
#print axioms PilotRoundTradeoff.growthBinary
