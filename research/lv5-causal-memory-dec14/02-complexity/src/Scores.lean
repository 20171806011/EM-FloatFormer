import Average

/-! Non-enumerative comparison for a whole finite graph. The two names
in each route fibre are distinguished by the second Bool. -/
namespace ChoiceBarrier
set_option linter.unusedSectionVars false
variable {V E A : Type} [Fintype V] [Nonempty V] [Fintype E] [Nonempty E]

abbrev Endpoints (V E : Type) := E → Bool → V
abbrev Tag := Bool × Bool

structure Plan (V E : Type) where
  first : V → Bool → Tag
  second : Tag → E → Bool → Tag
  last : Tag → Bool → Tag

def Exposure (g : Endpoints V E) (f : E → Bool → Bool → V → ℚ) :=
  (3/4:ℚ) * mean (fun e => mean (fun z => mean (fun s => f e s z (g e s)))) +
  (1/4:ℚ) * mean (fun e => mean (fun z => mean (fun x => mean (fun s => f e s z x))))

theorem exposure_const (g : Endpoints V E) (a : ℚ) :
    Exposure g (fun _ _ _ _ => a) = a := by
  simp only [Exposure,mean_const]
  ring

theorem exposure_mono (g : Endpoints V E) {f h : E → Bool → Bool → V → ℚ}
    (le : ∀ e s z x, f e s z x ≤ h e s z x) : Exposure g f ≤ Exposure g h := by
  unfold Exposure
  exact add_le_add
    (mul_le_mul_of_nonneg_left (mean_mono fun e => mean_mono fun z => mean_mono fun s => le e s z _) (by norm_num))
    (mul_le_mul_of_nonneg_left (mean_mono fun e => mean_mono fun z => mean_mono fun x => mean_mono fun s => le e s z x) (by norm_num))

theorem exposure_add (g : Endpoints V E) (f h : E → Bool → Bool → V → ℚ) :
    Exposure g (fun e s z x => f e s z x + h e s z x) = Exposure g f + Exposure g h := by
  simp only [Exposure,mean_add]
  ring

theorem exposure_mul (g : Endpoints V E) (a : ℚ) (f : E → Bool → Bool → V → ℚ) :
    Exposure g (fun e s z x => a * f e s z x) = a * Exposure g f := by
  simp only [Exposure,mean_mul]
  ring

theorem exposure_sub (g : Endpoints V E) (f h : E → Bool → Bool → V → ℚ) :
    Exposure g (fun e s z x => f e s z x - h e s z x) = Exposure g f - Exposure g h := by
  simp only [Exposure,mean_sub]
  ring

def hitSide (P : Plan V E) (e : E) (s z : Bool) (x : V) : ℚ :=
  mean (fun d => one ((P.second (P.first x z) e d).1 = s))

def routeProb (r z : Bool) : ℚ := bsc (7/8) r z

def hitBoth (P : Plan V E) (e : E) (s z : Bool) (x : V) : ℚ :=
  routeProb (P.first x z).1 z * hitSide P e s z x

def bad (P : Plan V E) (_ : E) (_ z : Bool) (x : V) : ℚ :=
  one ((P.first x z).1 ≠ z)

def goodRoute (P : Plan V E) := ∀ x z, (P.first x z).1 = z

def repair (P : Plan V E) : Plan V E :=
  { P with first := fun x z => if (P.first x z).1 = z then P.first x z else (z,false) }

theorem repaired (P : Plan V E) : goodRoute (repair P) := by
  intro x z
  change (if (P.first x z).1 = z then P.first x z else (z,false)).1 = z
  split <;> simp_all

theorem side_bounds (P : Plan V E) (e : E) (s z : Bool) (x : V) :
    0 ≤ hitSide P e s z x ∧ hitSide P e s z x ≤ 1 := by
  unfold hitSide
  constructor
  · rw [← mean_const (A:=Bool) 0]
    exact mean_mono fun d => one_nonneg _
  rw [← mean_const (A:=Bool) 1]
  exact mean_mono fun d => one_le _

theorem route_bounds (r z : Bool) :
    0 ≤ routeProb r z ∧ routeProb r z ≤ 7/8 := by
  unfold routeProb bsc
  split <;> norm_num

theorem repair_cell (P : Plan V E) (e : E) (s z : Bool) (x : V) :
    hitBoth P e s z x ≤ hitBoth (repair P) e s z x + (1/8)*bad P e s z x := by
  by_cases h : (P.first x z).1 = z
  · simp [hitBoth,hitSide,repair,bad,one,h]
  have h₀ : hitBoth P e s z x ≤ 1/8 := by
    simp only [hitBoth,routeProb,bsc,ite_eq_right h]
    have hs := (side_bounds P e s z x).2
    linarith
  have h₁ : 0 ≤ hitBoth (repair P) e s z x :=
    mul_nonneg (route_bounds _ _).1 (side_bounds _ e s z x).1
  simpa [bad,one,h] using (show hitBoth P e s z x ≤ hitBoth (repair P) e s z x + (1/8) by
    linarith only [h₀,h₁])

theorem repair_total (g : Endpoints V E) (P : Plan V E) :
    Exposure g (hitBoth P) ≤ Exposure g (hitBoth (repair P)) + (1/8)*Exposure g (bad P) := by
  have h := exposure_mono g (repair_cell P)
  rw [exposure_add,exposure_mul] at h
  exact h

def edgeCut (g : Endpoints V E) (c : V → Bool) (e : E) : ℚ := one (c (g e false) ≠ c (g e true))

def cut (g : Endpoints V E) (c : V → Bool) : ℚ := mean (edgeCut g c)

def side (a b : Bool) : Bool := decide (a = b)

theorem edge_limit (g : Endpoints V E) (c : V → Bool) (e : E) (h : Bool → Bool) :
    mean (fun s : Bool => one (h (c (g e s)) = s)) ≤ (1 + edgeCut g c e)/2 := by
  rw [mean_bool]
  by_cases h₀ : c (g e false) = c (g e true)
  · rw [h₀]
    cases h (c (g e true)) <;> norm_num [edgeCut,one,h₀]
  have hf := one_le (h (c (g e false)) = false)
  have ht := one_le (h (c (g e true)) = true)
  rw [show edgeCut g c e = 1 by simp [edgeCut,one,h₀]]
  linarith only [hf,ht]

theorem edge_attain (g : Endpoints V E) (c : V → Bool) (e : E) :
    mean (fun s : Bool => one (side (c (g e s)) (c (g e true)) = s)) =
      (1 + edgeCut g c e)/2 := by
  rw [mean_bool]
  by_cases h : c (g e false) = c (g e true) <;> simp [edgeCut,side,one,h]

def compiler (g : Endpoints V E) (c : V → Bool) : Plan V E where
  first x z := (z,c x)
  second m j d := (side m.2 (c (g j true)), d)
  last k y := (y,k.2)

theorem fallback_part (P : Plan V E) (e : E) (z : Bool) (x : V) :
    mean (fun s => hitBoth P e s z x) = routeProb (P.first x z).1 z / 2 := by
  simp only [hitBoth,mean_mul,hitSide]
  rw [mean_swap]
  simp only [fair_hit,mean_const]
  ring

def payload (P : Plan V E) (z : Bool) (x : V) : Bool := (P.first x z).2

theorem truthful_part (g : Endpoints V E) (P : Plan V E) (h : goodRoute P) (e : E)
    (z : Bool) :
    mean (fun s => hitBoth P e s z (g e s)) ≤ (7/8)*((1 + edgeCut g (payload P z) e)/2) := by
  have h' : ∀ x z, (P.first x z).1 = z := h
  simp only [hitBoth,h',routeProb,bsc,ite_true,mean_mul,hitSide]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mean_swap]
  have hh (s : Bool) : P.first (g e s) z = (z,payload P z (g e s)) :=
    Prod.ext (h _ _) rfl
  simp only [hh]
  rw [←mean_const (A:=Bool) ((1 + edgeCut g (payload P z) e)/2)]
  apply mean_mono
  intro d
  exact edge_limit g (payload P z) e (fun c => (P.second (z,c) e d).1)

theorem truthful_attain (g : Endpoints V E) (c : V → Bool) (e : E) (z : Bool) :
    mean (fun s => hitBoth (compiler g c) e s z (g e s)) =
      (7/8)*((1 + edgeCut g c e)/2) := by
  have he (s : Bool) : hitBoth (compiler g c) e s z (g e s) =
      (7/8)*one (side (c (g e s)) (c (g e true)) = s) := by
    change (if z = z then (7/8:ℚ) else 1-7/8) *
      mean (fun _ : Bool => one (side (c (g e s)) (c (g e true)) = s)) = _
    rw [ite_eq_left rfl,mean_const]
  simp only [he,mean_mul,edge_attain]

theorem proper_bound (g : Endpoints V E) (P : Plan V E) (h : goodRoute P) (k : ℚ)
    (cap : ∀ c : V → Bool, cut g c ≤ k) :
    Exposure g (hitBoth P) ≤ (7/8)*(1/2+(3/8)*k) := by
  have ht :
      mean (fun e => mean (fun z => mean (fun s => hitBoth P e s z (g e s)))) ≤
        (7/8) * (1+k)/2 := by
    calc
      _ ≤ mean (fun e => mean (fun z => (7/8)*((1 + edgeCut g (payload P z) e)/2))) := by
        exact mean_mono fun e => mean_mono (truthful_part g P h e)
      _ = (7/8)*mean (fun z => (1+cut g (payload P z))/2) := by
        rw [mean_swap]
        simp only [div_eq_mul_inv, mul_comm _ (2:ℚ)⁻¹,mean_mul,mean_add,mean_const,cut]
      _ ≤ _ := by
        have h₀ : mean (fun z => (1+cut g (payload P z))/2) ≤ (1+k)/2 := by
          rw [←mean_const (A:=Bool) ((1+k)/2)]
          apply mean_mono
          intro z
          linarith only [cap (payload P z)]
        linarith only [h₀]
  have hf :
      mean (fun e => mean (fun z => mean (fun x => mean (fun s => hitBoth P e s z x)))) =
      (7/8)/2 := by
    have h' : ∀ x z, (P.first x z).1 = z := h
    simp only [fallback_part,h',routeProb,bsc,ite_true,mean_const]
  rw [Exposure,hf]
  linarith only [ht]

theorem proper_attain (g : Endpoints V E) (c : V → Bool) :
    Exposure g (hitBoth (compiler g c)) = (7/8)*(1/2+(3/8)*cut g c) := by
  simp only [Exposure,truthful_attain,fallback_part]
  have t (x : V) (z : Bool) : routeProb ((compiler g c).first x z).1 z = 7/8 := by
    simp [compiler,routeProb,bsc]
  simp only [t,mean_const,div_eq_mul_inv,mul_comm _ (2:ℚ)⁻¹,mean_mul,mean_add,cut]
  ring

def lossU (g : Endpoints V E) (P : Plan V E) : ℚ :=
  (3/32)*((7/8)*(7/8)-Exposure g (hitBoth P))

def lossV (g : Endpoints V E) (P : Plan V E) : ℚ :=
  (3/16)*Exposure g (bad P)

def tariff : ℚ := 63/2048

theorem exchange (g : Endpoints V E) (P : Plan V E) (k : ℚ)
    (cap : ∀ c : V → Bool, cut g c ≤ k) :
    tariff*(1-k) ≤ lossU g P + lossV g P/16 := by
  have he := repair_total g P
  have hb := proper_bound g (repair P) (repaired P) k cap
  unfold tariff lossU lossV
  linarith only [he,hb]

theorem attained (g : Endpoints V E) (c : V → Bool) :
    lossU g (compiler g c) = tariff*(1-cut g c) ∧ lossV g (compiler g c) = 0 := by
  constructor
  · rw [lossU,proper_attain]
    unfold tariff
    ring
  · unfold lossV
    rw [show bad (compiler g c) = fun _ _ _ _ => 0 by funext e s z x; simp [bad,compiler,one],
       exposure_const,mul_zero]

end ChoiceBarrier
