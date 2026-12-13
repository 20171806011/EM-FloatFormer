import LowCap

noncomputable section
namespace Pace
open Finset

def two (x y z : ℝ) : Plan := .ask x (.ask y .stop .stop) (.ask z .stop .stop)
def chord (p : ℝ) := 4+H+J*(1/4-p)
def weight (p : ℝ) := 144*(1/4-p)

theorem two_ok {x y z : ℝ} (h : admissible x y z) :
    fits 2 1 (two x y z) ∧ failure miss (two x y z) = P x y ∧
    energy holdClock miss (two x y z) = K x y z := by
  obtain ⟨hx,hy,hz,hxy,hxz⟩ := h
  have hu : 0 ≤ 1-x := by linarith
  have hv : 0 ≤ 1-y := by linarith
  refine ⟨?_,?_,?_⟩
  · simp [two,fits,hx,hy,hz]
    constructor <;> linarith
  · simp [two,failure,miss,max_eq_left hu,max_eq_left hv,P]
  · simp [two,energy,miss,max_eq_left hu,K,C]

theorem two_normal {T : Plan} (ht : fits 2 1 T) :
    ∃ x y z : ℝ, admissible x y z ∧ failure miss T = P x y ∧
      energy holdClock miss T = K x y z ∧ (fixed T → z=y) := by
  cases T with
  | stop => exact False.elim ht
  | ask x m h =>
    cases m with
    | stop => exact False.elim ht.2.1
    | ask y m m' =>
      cases h with
      | stop => exact False.elim ht.2.2
      | ask z h h' =>
        simp [fits] at ht
        obtain ⟨hx,⟨hy,⟨rfl,hmy⟩,rfl,_⟩,hz,⟨rfl,hhz⟩,rfl,_⟩ := ht
        have he : admissible x y z := ⟨hx,hy,hz,by linarith,by linarith⟩
        obtain ⟨_,hp,hk⟩ := two_ok he
        refine ⟨x,y,z,he,hp,hk,?_⟩
        intro hf
        have hh := hf.1
        injection hh with heq
        exact heq.symm

theorem two_pre {ι : Type} [Fintype ι] (q : ι → ℝ) (T : ι → Plan) {p : ℝ}
    (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) (ht : ∀ i, fits 2 1 (T i))
    (hf : ∀ i, fixed (T i)) (hp : 0 < p) (hp' : p ≤ 1/4)
    (he : ∑ i, q i * failure miss (T i) ≤ p) :
    1/p+H ≤ ∑ i, q i * energy holdClock miss (T i) := by
  have h : ∀ i, 1/p+H+1/p^2*p ≤ energy holdClock miss (T i) + 1/p^2*failure miss (T i) := by
    intro i
    obtain ⟨x,y,z,⟨hx,hy,_,hl,_⟩,hp0,hk,hf0⟩ := two_normal (ht i)
    rw [hp0,hk,hf0 (hf i)]
    exact fixed_two_support hx hy hl hp hp'
  have hh := integrate q (fun i => energy holdClock miss (T i)) (fun i => failure miss (T i))
    hq hs (by positivity : (0:ℝ) ≤ 1/p^2) h he
  linarith

theorem two_chord {ι : Type} [Fintype ι] (q : ι → ℝ) (T : ι → Plan) {p : ℝ}
    (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) (ht : ∀ i, fits 2 1 (T i))
    (he : ∑ i, q i * failure miss (T i) ≤ p) :
    chord p ≤ ∑ i, q i * energy holdClock miss (T i) := by
  have h : ∀ i, 4+H+J/4 ≤ energy holdClock miss (T i) + J*failure miss (T i) := by
    intro i
    obtain ⟨x,y,z,hg,hp,hk,_⟩ := two_normal (ht i)
    rw [hp,hk]
    exact chord_support hg
  have hh := integrate q (fun i => energy holdClock miss (T i)) (fun i => failure miss (T i))
    hq hs (show 0 ≤ J by norm_num [J]) h he
  unfold chord
  linarith

theorem two_curve {ι : Type} [Fintype ι] (q : ι → ℝ) (T : ι → Plan) {u : ℝ}
    (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) (ht : ∀ i, fits 2 1 (T i))
    (hu : 0 < u) (hu' : u ≤ 5/12)
    (he : ∑ i, q i * failure miss (T i) ≤ R u) :
    W u ≤ ∑ i, q i * energy holdClock miss (T i) := by
  have h : ∀ i, W u+slope u*R u ≤ energy holdClock miss (T i) + slope u*failure miss (T i) := by
    intro i
    obtain ⟨x,y,z,hg,hp,hk,_⟩ := two_normal (ht i)
    rw [hp,hk]
    exact low_support hg hu hu'
  have hl : 0 ≤ slope u := (show 0 ≤ J by norm_num [J]).trans (slope_floor hu hu')
  have hh := integrate q (fun i => energy holdClock miss (T i)) (fun i => failure miss (T i))
    hq hs hl h he
  linarith

theorem two_chord_attains {p : ℝ} (hl : 35/144 ≤ p) (hu : p ≤ 1/4) :
    ∃ S T : Plan, fits 2 1 S ∧ fits 2 1 T ∧ 0 ≤ weight p ∧ weight p ≤ 1 ∧
      weight p*failure miss S+(1-weight p)*failure miss T=p ∧
      weight p*energy holdClock miss S+(1-weight p)*energy holdClock miss T=chord p := by
  obtain ⟨h1,h2,h3⟩ := two_ok (show admissible (5/12) (7/12) tau by norm_num [admissible,tau])
  obtain ⟨g1,g2,g3⟩ := two_ok (show admissible (1/2) (1/2) (1/2) by norm_num [admissible])
  refine ⟨two (5/12) (7/12) tau,two (1/2) (1/2) (1/2),h1,g1,?_,?_,?_,?_⟩
  · unfold weight; linarith
  · unfold weight; linarith
  · rw [h2,g2]
    unfold P weight
    ring
  · rw [h3,g3]
    unfold K C cost holdClock H tau weight chord
    unfold H J
    ring

theorem two_endpoints {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1/2) :
    (∃ S : Plan, fits 2 1 S ∧ fixed S ∧ failure miss S = R u ∧
      energy holdClock miss S = 1/(R u)+H) ∧
    (u ≤ 5/12 → ∃ T : Plan, fits 2 1 T ∧ failure miss T = R u ∧
      energy holdClock miss T = W u) := by
  have hg : admissible u (1-u) (1-u) := ⟨hu,by linarith,by linarith,by linarith,by linarith⟩
  have he : P u (1-u) = R u := by unfold P R;ring
  obtain ⟨h1,h2,h3⟩ := two_ok hg
  constructor
  · refine ⟨two u (1-u) (1-u),h1,⟨rfl,rfl,trivial⟩,h2.trans he,?_⟩
    rw [h3,← full_two hu (by linarith)]
    unfold K
    ring
  · intro hl
    have hz : admissible u (1-u) tau :=
      ⟨hu,by linarith,by norm_num [tau],by linarith,by unfold tau; linarith⟩
    obtain ⟨g1,g2,g3⟩ := two_ok hz
    exact ⟨two u (1-u) tau,g1,g2.trans he,g3⟩

theorem deterministic_at_cap {T : Plan} (ht : fits 2 1 T) (hp : failure miss T ≤ cap) :
    37093/4950 ≤ energy holdClock miss T := by
  obtain ⟨x,y,z,hg,hp0,hk,_⟩ := two_normal ht
  rw [hp0] at hp
  rw [hk]
  have h := deterministic_floor hg (show tau*(1-tau) ≤ cap by norm_num [tau,cap]) hp
  exact (show 37093/4950 ≤ 1/cap+H by norm_num [cap,H]).trans h

theorem randomization_only :
    R (10/21) = cap ∧ 1/cap+H=37093/4950 ∧ weight cap = 4/49 ∧
    chord cap = 743524/99225 ∧ 37093/4950-chord cap=97/436590 ∧
    35/144 < cap ∧ cap < 1/4 := by
  norm_num [cap,H,J,R,weight,chord]

end Pace
#print axioms Pace.two_ok
#print axioms Pace.two_normal
#print axioms Pace.two_pre
#print axioms Pace.two_chord
#print axioms Pace.two_curve
#print axioms Pace.two_chord_attains
#print axioms Pace.two_endpoints
#print axioms Pace.deterministic_at_cap
#print axioms Pace.randomization_only
