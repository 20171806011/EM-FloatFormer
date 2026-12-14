import Joint

noncomputable section
namespace RF4
open Width

theorem instantMiddle (p : ℝ) (x : Digit) :
    channel p x .mid false * channel p x .mid true = p*(1-p) ∧
    channel p x .mid true * channel p x .mid false = p*(1-p) := by
  unfold channel
  cases observed Cut.mid x <;> simp [mul_comm]

theorem lossCurve (p : ℝ) :
   optimum p true w3 w4 true = p + p^2*(1-2*p)/4 ∧
   optimum p true w4 w4 true = p + p^2*(1-2*p)/4 ∧
   optimum p true w2 w4 true = p + p*(1-2*p)/4 ∧
   optimum p false w2 w4 true = p + p*(1-2*p)/4 := by
   norm_num [optimum,bound,candidate,regular,forgot,narrow,wide,ev,small]
   repeat' first | apply And.intro | ring

theorem terminalStep (p : ℝ) :
   optimum p true w3 w3 true - optimum p true w3 w4 true = (1-2*p)*(1-p)^2/8 ∧
   optimum p true w3 w2 true - optimum p true w3 w3 true = (1-2*p)*(1-p)^2/8 := by
   norm_num [optimum,bound,candidate,regular,wide,ev,small]
   constructor <;> ring

def num8 (v : V) : Nat := 216*v.k0+36*v.k1+6*v.k2+v.k3

def opt8 (keep : Bool) (K L : Width) (act : Bool) : Nat :=
  min (num8 (candidate keep K L act false)) (num8 (candidate keep K L act true))

theorem evNominal (v : V) : ev (1/8) v = (num8 v : ℝ)/4096 := by
   simp [ev, num8]
   ring

theorem optNominal (keep act : Bool) (K L : Width) :
    optimum (1/8) keep K L act = (opt8 keep K L act : ℝ)/4096 := by
   unfold optimum opt8
   rw [evNominal, evNominal, Nat.cast_min]
   rcases le_total ((num8 (candidate keep K L act false)) : ℝ)
                   ((num8 (candidate keep K L act true)) : ℝ) with h|h
   · rw [min_eq_left (div_le_div_of_nonneg_right h (by norm_num)),min_eq_left h]
   · rw [min_eq_right (div_le_div_of_nonneg_right h (by norm_num)),min_eq_right h]

theorem nominalExactGrid (keep act : Bool) (K L : Width) :
   opt8 keep K L act ≤ 588 ↔ keep=true ∧ act=true ∧ (K=w3 ∨ K=w4) ∧ L=w4 := by
   cases keep <;> cases act <;> cases K <;> cases L <;> decide +kernel

theorem nominalPass (keep act : Bool) (K L : Width) :
    (∃ R : Machine K L, legal keep act R ∧
       risk (1/8) R ≤ optimum (1/8) true w4 w4 true + 1/64) ↔
       keep=true ∧ act=true ∧ (K=w3 ∨ K=w4) ∧ L=w4 := by
   rw [machineResource (by norm_num) (by norm_num), (lossCurve (1/8)).2.1, optNominal,
       ←nominalExactGrid]
   have castBound : ((opt8 keep K L act : ℝ) ≤ 588) ↔ opt8 keep K L act ≤ 588 := by
      exact_mod_cast Iff.rfl
   rw [←castBound]
   constructor <;> intro h <;> linarith

theorem uniformTolerance {p : ℝ} (hp : 0 ≤ p) (hq : 2*p ≤ 1) : asym p ≤ 1/64 := by
    let d := 1-2*p
    have hd : 0 ≤ d := sub_nonneg.mpr hq
    have hd' : d ≤ 1 := by unfold d; linarith
    have h₂ : 0 ≤ 1-d^2 := by nlinarith
    have h₃ : 2*d*(1-d^2) ≤ 1 := by
      nlinarith [sq_nonneg (d-(1-d^2)),mul_nonneg (sq_nonneg d) h₂]
    have he : asym p = d*(1-d^2)/32 := by unfold asym d; ring
    rw [he]
    linarith

theorem earlySameMachine {K : Width} (hk : K=w3 ∨ K=w4) :
    ∃ R : Machine K w4, legal true true R ∧ adaptiveSecond R ∧
    ∀ p : ℝ, risk p R = optimum p true w4 w4 true + asym p := by
   have ht : fits true K w4 true .all earlyThree := by
     rcases hk with rfl | rfl <;> decide +kernel
   obtain ⟨R,hl,hn,_,hs⟩ := fromTreeStrong ht
   have hw := earlyWitnesses.2.1
   refine ⟨R,hl,hs hw.2.1,?_⟩
   intro p
   rw [risk,hn,←evScore,hw.2.2,(lossCurve p).2.1]
   norm_num [ev,liftV,asym]
   ring

theorem noiseBlindPass (keep act : Bool) (K L : Width) :
    (∃ R : Machine K L, legal keep act R ∧
      ∀ p : ℝ, 0 ≤ p → 2*p ≤ 1 → risk p R ≤ optimum p true w4 w4 true + 1/64) ↔
      keep=true ∧ act=true ∧ (K=w3 ∨ K=w4) ∧ L=w4 := by
  constructor
  · rintro ⟨R,hl,hp⟩
    exact (nominalPass keep act K L).mp ⟨R,hl,hp (1/8) (by norm_num) (by norm_num)⟩
  · rintro ⟨rfl,rfl,hk,rfl⟩
    obtain ⟨R,hl,_,he⟩ := earlySameMachine hk
    refine ⟨R,hl,?_⟩
    intro p hp hq
    rw [he]
    linarith [uniformTolerance hp hq]

end RF4
