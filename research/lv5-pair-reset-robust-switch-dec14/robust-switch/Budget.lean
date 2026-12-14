import Operational

/-!
An exact all-budget reduction on a retry-priority cone. The projected
pilot selection probability is a function of the policy and budget
only. In particular, it is not selected after learning the kernel.
-/
namespace RobustSwitch
set_option maxHeartbeats 2500000

structure Cone (q : Law) : Prop where
  valid : q.valid
  ep : 0 < q.e
  c0 : 0 ≤ q.c
  f0 : 0 ≤ q.f
  cf : q.f ≤ q.c
  A0 : 0 ≤ q.A
  G0 : 0 ≤ q.G
  GB : q.B ≤ q.G
  density : q.A ≤ q.e * q.g
  priority : q.e * q.B ≤ q.a * q.A

def Range (u T : Rat) := 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ T ∧ T ≤ 1 ∧ (u=1 ∨ T=0)

def budget (q : Law) (u T : Rat) := 1 + q.e*u + q.a*T
def score (q : Law) (u s : Rat) := q.g + q.A*u + q.B*s

def rule (u s : Rat) : Flow :=
  ⟨1,0,u,s,0,0,0,u,1-s,s,s,-s,0,0,0⟩

theorem rule_ok {u T s : Rat} (h : Range u T) (h0 : 0 ≤ s) (h1 : s ≤ T) :
    (rule u s).ok := by
  unfold Range at h
  simp [rule,Flow.ok,Box] <;> grind

theorem rule_cost (q : Law) (u s : Rat) : cost q (rule u s) = budget q u s := by
  simp [cost,rule,budget]; grind

theorem rule_adv (q : Law) (u s : Rat) : adv q (rule u s) = score q u s := by
  simp [adv,rule,score,clean_id]; grind

def pilotDuty (b : Flow) :=
  if 0 ≤ (b.p-b.uF)/2-(b.p-b.hC) then (b.p-b.uF)/2-(b.p-b.hC) else 0

def totalDuty (b : Flow) := (b.r-b.w)/2 + pilotDuty b

def clip (b : Flow) (T : Rat) := if totalDuty b ≤ T then totalDuty b else T

theorem duty_bounds {b : Flow} (hb : b.ok) :
    0 ≤ pilotDuty b ∧ pilotDuty b ≤ (b.p-b.uF)/2 ∧
    (b.p-b.uF)/2 - pilotDuty b ≤ b.p-b.hC ∧
    0 ≤ totalDuty b ∧ totalDuty b ≤ b.d+b.p := by
  unfold Flow.ok Box at hb
  unfold totalDuty pilotDuty
  split <;> grind

theorem clip_bounds {b : Flow} {T : Rat} (hb : b.ok) (hT : 0 ≤ T) :
    0 ≤ clip b T ∧ clip b T ≤ T := by
  have := (duty_bounds hb).2.2.2.1
  unfold clip
  split <;> grind

theorem pilot_charge {b : Flow} {q : Law} (hb : b.ok) (h : Cone q) :
    q.a * pilotDuty b ≤ q.e*b.hE + q.c*b.hC + q.f*b.hF := by
  have he := h.ep
  have hc := h.c0
  have hf := h.f0
  have hcf := h.cf
  unfold Flow.ok Box at hb
  have e := Rat.mul_nonneg (a:=q.e) (b:=b.hE) (by grind) (by grind)
  have c := Rat.mul_nonneg (a:=q.c) (b:=b.hC) hc (by grind)
  have f := Rat.mul_nonneg (a:=q.f) (b:=b.hF) hf (by grind)
  have t := Rat.mul_nonneg (a:=q.f) (b:=b.p-b.hC) hf (by grind)
  have t' := Rat.mul_nonneg (a:=q.c-q.f) (b:=b.p-b.hF) (by grind) (by grind)
  have v := Rat.mul_nonneg (a:=q.c+q.f) (b:=b.hF+b.uF) (by grind) (by grind)
  unfold Law.a pilotDuty
  split <;> grind

theorem drive_charge {b : Flow} {q : Law} (hb : b.ok) (h : Cone q) :
    b.d+b.p + q.e*b.l + q.a * totalDuty b ≤ cost q b := by
  have hh := pilot_charge hb h
  have hc := h.c0
  have hf := h.f0
  unfold Flow.ok Box at hb
  have t := Rat.mul_nonneg (a:=q.a) (b:=b.r+b.w)
    (by unfold Law.a; grind) (by grind)
  unfold totalDuty cost; grind

theorem drive_gain {b : Flow} {q : Law} (hb : b.ok) (h : Cone q) :
    adv q b ≤ (b.d+b.p)*q.g + b.l*q.A + totalDuty b*q.B := by
  obtain ⟨_,hv,hd,_⟩ := duty_bounds hb
  have gc := h.cf
  have hp := h.GB
  have id := clean_id q
  unfold Flow.ok Box at hb
  have t := Rat.mul_nonneg (a:=q.g) (b:=b.d-b.r-b.t)
    (by unfold Law.g; grind) (by grind)
  have a := Rat.mul_nonneg (a:=q.A) (b:=b.l+b.r+b.p-b.x-b.y-b.uE) h.A0 (by grind)
  have c := Rat.mul_nonneg (a:=q.G) (b:=b.r+b.hC-b.z-b.uC) h.G0 (by grind)
  have g := Rat.mul_nonneg (a:=q.G) (b:=b.p-b.hC-((b.p-b.uF)/2-pilotDuty b))
    h.G0 (by grind)
  have f := Rat.mul_nonneg (a:=q.G-q.B) (b:=(b.p-b.uF)/2-pilotDuty b)
    (by grind) (by grind)
  unfold adv totalDuty
  rw [id] at c g f ⊢
  grind

theorem reallocate {d l y u T : Rat} {q : Law} (h : Cone q) (hu : Range u T)
    (hd : d ≤ 1) (hl : l ≤ 1) (hy : 0 ≤ y)
    (hc : d + q.e*l + q.a*y ≤ budget q u T) :
    d*q.g + l*q.A + y*q.B ≤ score q u (if y ≤ T then y else T) := by
  have he := h.ep
  have hgg := h.cf
  have hg : 0 ≤ q.g := by unfold Law.g; grind
  have ha := h.A0
  have hp := h.priority
  have hk := h.density
  unfold budget at hc
  unfold score
  have h1 := Rat.mul_nonneg (a:=q.A) (b:=1+q.e*u+q.a*T-(d+q.e*l+q.a*y)) ha (by grind)
  have h2 := Rat.mul_nonneg (a:=1-d) (b:=q.e*q.g-q.A) (by grind) (by grind)
  split
  · rcases hu.2.2.2.2 with hu|hT
    · have h3 := Rat.mul_nonneg (a:=1-d) (b:=q.g) (by grind) hg
      have h4 := Rat.mul_nonneg (a:=1-l) (b:=q.A) (by grind) ha
      rw [hu]
      grind
    · have yy : y = 0 := by grind
      rw [yy,hT] at h1
      apply Classical.byContradiction
      intro hm
      have h3 := Rat.mul_pos (a:=q.e) (b:=d*q.g+l*q.A-(q.g+q.A*u)) he (by grind)
      grind
  · have h3 := Rat.mul_nonneg (a:=q.a*q.A-q.e*q.B) (b:=y-T) (by grind) (by grind)
    apply Classical.byContradiction
    intro hm
    have h4 := Rat.mul_pos (a:=q.e) (b:=d*q.g+l*q.A+y*q.B-(q.g+q.A*u+q.B*T))
      he (by grind)
    grind

theorem common_projection {b : Flow} {u T : Rat} {q : Law}
    (hb : b.ok) (h : Cone q) (hu : Range u T) (hc : cost q b ≤ budget q u T) :
    adv q b ≤ score q u (clip b T) := by
  have h1 := drive_gain hb h
  have h2 := drive_charge hb h
  have h3 := (duty_bounds hb).2.2.2.1
  unfold Flow.ok Box at hb
  have h4 := reallocate (d:=b.d+b.p) (l:=b.l) h hu (by grind) (by grind) h3 (by grind)
  unfold clip
  exact Rat.le_trans h1 h4

def Aligned (K : Law → Prop) (c u T : Rat) := ∀ q, K q → Cone q ∧ c = budget q u T

theorem exact_switch {K : Law → Prop} {c u T : Rat} (h : Aligned K c u T)
    (hu : Range u T) (v : Law → Rat) :
    Online K c v ↔ ∃ s : Rat, 0 ≤ s ∧ s ≤ T ∧ ∀ q, K q → v q ≤ score q u s := by
  rw [flow_iff]
  constructor
  · rintro ⟨b,hb,hw⟩
    obtain ⟨h0,h1⟩ := clip_bounds hb hu.2.2.1
    refine ⟨clip b T,h0,h1,?_⟩
    intro q hq
    obtain ⟨hc,he⟩ := h q hq
    obtain ⟨hm,hv⟩ := hw q hq
    rw [he] at hm
    exact Rat.le_trans hv (common_projection hb hc hu hm)
  · rintro ⟨s,h0,h1,hw⟩
    refine ⟨rule u s,rule_ok hu h0 h1,?_⟩
    intro q hq
    obtain ⟨hc,he⟩ := h q hq
    rw [rule_cost,rule_adv,he]
    have hc' := hc.c0
    have hf' := hc.f0
    have h2 := Rat.mul_nonneg (a:=q.a) (b:=T-s) (by unfold Law.a; grind) (by grind)
    exact ⟨by unfold budget; grind,hw q hq⟩

end RobustSwitch
