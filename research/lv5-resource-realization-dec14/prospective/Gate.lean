import Pairing

/- Transfer from an independent deployment mean audit to a resource
   discriminator. These are deterministic implications, not measurements. -/
namespace Cut
set_option maxHeartbeats 2500000

theorem equalTemplates (x y : Rat) :
    mixed (12/20) (5/20) false x y * mixed (12/20) (5/20) false x y +
      mixed (12/20) (5/20) true x y * mixed (12/20) (5/20) true x y =
    mixed (13/20) 0 false x y * mixed (13/20) 0 false x y +
      mixed (13/20) 0 true x y * mixed (13/20) 0 true x y := by
  rw [blindGram,blindGram]; grind

theorem transferOne (g f z : Rat) :
    (g-z)*(g-z) ≤ 2*((g-f)*(g-f)+(f-z)*(f-z)) := by
  have h := sqNonneg (g-2*f+z); grind

def quad : List Rat → List Rat → Rat
  | b::bs,c::cs => (b-c)*(b-c)+quad bs cs
  | _,_ => 0

theorem transferVec (a c : Rat) (t : Bool) (x : Input) (f z : List Rat)
    (hx : x.length=z.length) (hf : f.length=z.length) :
    ordinary a c t z x ≤ 2*(ordinary a c t f x + quad f z) := by
  induction z generalizing x f with
  | nil => simp at hx hf; subst x f; simp [ordinary,quad]; grind
  | cons v vs ih =>
    cases x with
    | nil => simp at hx
    | cons r rs =>
      cases f with
      | nil => simp at hf
      | cons u us =>
        have hu := transferOne (source a c t r) u v
        have hv := ih rs us (by simpa using hx) (by simpa using hf)
        rw [ordinary,ordinary,quad]; grind

def discrepancy (t : Bool) (f : Input → List Rat) :=
  rs (worlds 3) (fun x => ordinary (12/20) (5/20) t (f x) x)
def deployed {L : Nat} (P : Oracle 3 L) (f : Input → List Rat) :=
  rs (worlds 3) (fun x => quad (f x) (P.predict (P.tag x)))

theorem transferFloor {L : Nat} (P : Oracle 3 L) (h : L ≤ 4)
    (t : Bool) (f : Input → List Rat) (hf : ∀ x ∈ worlds 3, (f x).length=3) :
    4 ≤ 2*(discrepancy t f + deployed P f) := by
  have hm := oracleFloor P (12/20) (5/20) (by grind) (by grind) t 1 (by decide) (by omega)
  have hu : 4 ≤ P.risk (12/20) (5/20) t := by
    exact Rat.le_trans (by simp; grind) hm
  apply Rat.le_trans hu
  unfold Oracle.risk discrepancy deployed
  rw [← rsPlus,← rsScale]
  apply rsMono
  intro x hx
  have hl := (worldWidth 3 x).mp hx
  rw [ordinaryLoss _ _ _ _ _ (hl.trans (P.width _).symm)]
  exact transferVec _ _ _ _ _ _ (hl.trans (P.width _).symm) ((hf _ hx).trans (P.width _).symm)

theorem lockRejectsTwo {L : Nat} (P Q : Oracle 3 L) (h : L ≤ 4)
    (f g : Input → List Rat) (hf : ∀ x ∈ worlds 3, (f x).length=3)
    (hg : ∀ x ∈ worlds 3, (g x).length=3)
    (ok : discrepancy false f + discrepancy true g ≤ 384/200) :
    384/192 < deployed P f + deployed Q g := by
  have hp := transferFloor P h false f hf
  have hq := transferFloor Q h true g hg
  grind

theorem parityCosts (d : Nat) (hd : d ≤ 3) (t : Bool) :
    riskSum (12/20) (5/20) (witness (12/20) (5/20) t 3 d) = (d:Rat)*4 ∧
    riskSum (13/20) 0 (witness (13/20) 0 t 3 d) = 0 := by
  rw [witnessLoss _ _ _ _ _ hd,witnessLoss _ _ _ _ _ hd]; simp; grind

theorem noiseEnvelope (f g : Rat) (hf : -1 ≤ f ∧ f ≤ 1) (hg : -1 ≤ g ∧ g ≤ 1) :
    let d := (f-g)*(f-g)
    let t := ((1+f)/2)*((1-g)*(1-g)) + ((1-f)/2)*((-1-g)*(-1-g))
    t ≤ 4 ∧ t*t ≤ 1+6*d := by
  rw [properScore]
  have h := sqNonneg f
  have e := sqNonneg (f-g)
  have a := Rat.mul_nonneg (by grind : 0 ≤ 2-f+g) (by grind : 0 ≤ 2+f-g)
  have b := Rat.mul_nonneg (by grind : 0 ≤ 1-f) (by grind : 0 ≤ 1+f)
  have v : 0 ≤ 1-f*f+(f-g)*(f-g) := by grind
  have u := Rat.mul_le_mul_of_nonneg_right (by grind :
    1-f*f+(f-g)*(f-g) ≤ 1+(f-g)*(f-g)) v
  have h4 : (f-g)*(f-g) ≤ 4 := by grind
  have z := Rat.mul_le_mul_of_nonneg_right (by grind :
    1-f*f+(f-g)*(f-g) ≤ 1+(f-g)*(f-g)) (by grind : 0 ≤ 1+(f-g)*(f-g))
  have q := Rat.mul_le_mul_of_nonneg_right h4 e
  have g1 := Rat.mul_nonneg (by grind : 0 ≤ 1+f) (by grind : 0 ≤ 1+g)
  have g2 := Rat.mul_nonneg (by grind : 0 ≤ 1-f) (by grind : 0 ≤ 1-g)
  have g3 := Rat.mul_nonneg (by grind : 0 ≤ 1+g) (by grind : 0 ≤ 1-g)
  grind

def varA : Rat := 16/131072 + (12*384)/(131072*131071)
def varB : Rat := (2*384)/(131072*131071)

theorem falseGate (d v : Rat) (hd : 1/200 ≤ d) (hv : v ≤ varA*d+varB) :
    25*v ≤ v + (d-1/1000)*(d-1/1000) := by
  have h := sqNonneg (d-1/200)
  unfold varA varB at hv; grind

theorem missedGate (v : Rat) (hv : v ≤ varB) :
    1000*v ≤ 43*(v + (1/1000)*(1/1000)) := by
  unfold varB at hv; grind

theorem halfResidualCounterexample :
    let oneClass : Rat := ((-7/8+7/24)*(-7/8+7/24) + (-1/8+7/24)*(-1/8+7/24) +
                     (1/8+7/24)*(1/8+7/24))/4
    (3/8)*(3/8)-oneClass = (1/192:Rat) := by grind

end Cut
