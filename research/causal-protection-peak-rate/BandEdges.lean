import PeakOrders
namespace Reveal
variable {J X O : Type} [Fintype J] [DecidableEq J] [Fintype O]
variable {S : Book J} {P : Process S X O} {s k r t T c m A : ℕ}
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {q : X → ℕ → J → K}

def pairFloor (A T m : ℕ) := min (T-(m+1)) (A^m)+(m-1)

def tailRoof (A T m : ℕ) := min (T-2) ((m+1+thinBill A m)/2)

def quoteRate (A T m : ℕ) (atPeak : ℕ → ℕ → ℕ → ℕ) :=
  max (roundRate (T-2) (m+2)) (roundRate (atPeak A T m) (m+1))

theorem quote_iff (a : ℕ → ℕ → ℕ → ℕ) :
    quoteRate A T m a≤c ↔ T-2≤c*(m+2) ∧ a A T m≤c*(m+1) := by
  rw [quoteRate,max_le_iff,round_iff (by omega),round_iff (by omega)]

theorem critical_floor (wide : 2≤Fintype.card O) (large : 8≤m)
    (start : Fintype.card O^m≤T) (ok : PhysicalAt O T c) :
    pairFloor (Fintype.card O) T m≤c*(m+1) := by
  let s := T-(m+1)
  let p := min s ((Fintype.card O)^m)
  have room := (band_slots wide (show 2≤m by omega)).trans start
  have h := address_obligation (s:=s) (p:=p) (n:=m-1) (k:=m-1)
    wide ok (by simp [flatSupply,p]) (by rw [Nat.sub_add_cancel (show 1≤m by omega)];exact min_le_right _ _)
    (by simp [flatSupply,s];omega) (by simp [flatSupply,s];omega)
  change c*s+(p+(m-1))≤c*T at h
  have a : c*T=c*s+c*(m+1) := by rw [←Nat.mul_add,show s+(m+1)=T by unfold s;omega]
  change p+(m-1)≤_
  omega

theorem critical_roof (wide : 2≤Fintype.card O) (large : 8≤m)
    (start : Fintype.card O^m≤T) (ok : SoftOn P (flatSupply 1) T q)
    (x : X) (stop : s+(m+1)=T) :
    width (cell P x s)≤tailRoof (Fintype.card O) T m := by
  have mass := (square_margin wide large).trans start
  have gap := Nat.mul_le_mul_left (4*m) large
  have a := soft_width ok x (show s≤T by omega)
  simp only [flatSupply,one_mul] at a
  have b := thin_active ok (show s+m+1=T by omega) x
  unfold tailRoof
  unfold fractionNeed at a
  split_ifs at a <;> omega

theorem rate_sandwich (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (wide : 2≤Fintype.card O) (large : 8≤m) (band : Band (Fintype.card O) T m) :
    quoteRate (Fintype.card O) T m pairFloor≤hardRate wide T ∧
    hardRate wide T≤softRate F wide T ∧
    softRate F wide T≤quoteRate (Fintype.card O) T m tailRoof := by
  refine ⟨(quote_iff pairFloor).mpr ⟨lower_band wide (by omega) band,
    critical_floor wide large band.1 (hard_attains wide T)⟩,rate_order F wide T,?_⟩
  have price := (quote_iff (A:=Fintype.card O) (T:=T) (m:=m) tailRoof).mp le_rfl
  apply least_soft
  apply (peak_soft_exact wide large band).mpr
  refine ⟨price.1,?_⟩
  intro I Y fi de C R z g x s stop
  exact (critical_roof wide large band.1 g x stop).trans price.2

theorem front_band_exact (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (wide : 2≤Fintype.card O) (large : 8≤m) (band : Band (Fintype.card O) T m)
    (front : T-(m+1)≤(Fintype.card O)^m) :
    hardRate wide T=roundRate (T-2) (m+1) ∧
    softRate F wide T=roundRate (T-2) (m+1) := by
  obtain ⟨lo,mid,hi⟩ := rate_sandwich F wide large band
  have mass := (band_slots wide (show 2≤m by omega)).trans band.1
  have g := ((quote_iff pairFloor).mp lo).2
  rw [pairFloor,min_eq_left front,show T-(m+1)+(m-1)=T-2 by omega] at g
  have low := (round_iff (by omega : 0<m+1)).mpr g
  have cost : T-2≤roundRate (T-2) (m+1)*(m+1) :=
    (round_iff (by omega)).mp le_rfl
  have high := hi.trans ((quote_iff tailRoof).mpr
    ⟨cost.trans (Nat.mul_le_mul_left _ (by omega)),(min_le_left _ _).trans cost⟩)
  exact ⟨le_antisymm (mid.trans high) low,le_antisymm high (low.trans mid)⟩

theorem back_band_exact (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (wide : 2≤Fintype.card O) (large : 8≤m) (band : Band (Fintype.card O) T m)
    (back : tailRoof (Fintype.card O) T m≤roundRate (T-2) (m+2)*(m+1)) :
    hardRate wide T=roundRate (T-2) (m+2) ∧
    softRate F wide T=roundRate (T-2) (m+2) := by
  obtain ⟨lo,mid,hi⟩ := rate_sandwich F wide large band
  have low := (round_iff (by omega : 0<m+2)).mpr ((quote_iff pairFloor).mp lo).1
  have high := hi.trans ((quote_iff tailRoof).mpr
    ⟨(round_iff (by omega)).mp le_rfl,back⟩)
  exact ⟨le_antisymm (mid.trans high) low,le_antisymm high (low.trans mid)⟩

theorem binary_two_rates (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    let wide : 2≤Fintype.card Bool := by decide
    hardRate wide 2060=172 ∧ softRate F wide 2060=172 ∧
    hardRate wide 4000=308 ∧ softRate F wide 4000=308 := by
  have wide : 2≤Fintype.card Bool := by decide
  obtain ⟨a,b⟩ := front_band_exact (m:=11) (T:=2060) F wide (by decide) (by unfold Band;decide) (by decide)
  obtain ⟨c,d⟩ := back_band_exact (m:=11) (T:=4000) F wide (by decide) (by unfold Band;decide) (by decide)
  exact ⟨a,b,c,d⟩

#print axioms quote_iff
#print axioms critical_floor
#print axioms critical_roof
#print axioms rate_sandwich
#print axioms front_band_exact
#print axioms back_band_exact
#print axioms binary_two_rates
end Reveal
