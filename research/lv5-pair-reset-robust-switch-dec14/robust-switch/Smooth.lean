import Interval

/- Exact smooth-envelope certificate. This is a continuum of planned
   laws, not the chord through the two endpoint distributions. -/
namespace RobustSwitch
set_option maxHeartbeats 2800000

def active (T : Rat) := if T ≤ 48/187 then T else 48/187
def leastLaw (T : Rat) : Rat :=
  if T ≤ 48/205 then 1 else
    if T ≤ 48/187 then (144-531*T)/(84*T) else 5/14
def slope (t d : Rat) := -144+531*d+84*d*t

theorem interior {T : Rat} (h : 48/205 < T) (k : T ≤ 48/187) :
    let t := (144-531*T)/(84*T)
    5/14 ≤ t ∧ t ≤ 1 ∧ slope t T = 0 := by
  let t := (144-531*T)/(84*T)
  have hp : 0 < 84*T := by grind
  have e : t*(84*T) = 144-531*T := by
    unfold t; rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)]
  change 5/14 ≤ t ∧ t ≤ 1 ∧ slope t T = 0
  refine ⟨?_,?_,by unfold slope; grind⟩
  · apply Classical.byContradiction
    intro hn
    have hw := Rat.mul_pos (a:=5/14-t) (b:=84*T) (by grind) hp
    grind
  · apply Classical.byContradiction
    intro hn
    have hw := Rat.mul_pos (a:=t-1) (b:=84*T) (by grind) hp
    grind

theorem curve_kkt {T : Rat} (h : 0 ≤ T) :
    let t := leastLaw T
    let d := active T
    5/14 ≤ t ∧ t ≤ 1 ∧ 0 ≤ d ∧ d ≤ T ∧ (d=T ∨ t=5/14) ∧
      (slope t d = 0 ∨ (t=1 ∧ slope t d ≤ 0)) := by
  dsimp [leastLaw,active]
  by_cases low : T ≤ 48/205
  · have h1 : T ≤ 48/187 := by grind
    simp [low,h1,slope] <;> grind
  · by_cases high : T ≤ 48/187
    · obtain ⟨a,b,e⟩ := interior (by grind) high
      simp [low,high] <;> grind
    · simp [low,high,slope] <;> grind

theorem quadratic (t r d : Rat) :
    8192 * (score (rising r) 1 d - score (rising t) 1 d) =
      (r-t)*slope t d + 42*d*((r-t)*(r-t)) := by
  obtain ⟨h1,h2,h3⟩ := up_affine t
  obtain ⟨e1,e2,e3⟩ := up_affine r
  unfold score slope; rw [h1,h2,h3,e1,e2,e3]; grind

theorem value_floor {T r : Rat} (h : 0 ≤ T) (hr : r ≤ 1) :
    score (rising (leastLaw T)) 1 (active T) ≤ score (rising r) 1 (active T) := by
  obtain ⟨_,_,hd,_,_,hs⟩ := curve_kkt h
  have e := quadratic (leastLaw T) r (active T)
  have sq' := Rat.mul_nonneg hd (sq (r-leastLaw T))
  rcases hs with hz | ⟨ht,hn⟩
  · rw [hz] at e; grind
  · have hp := Rat.mul_nonneg (a:=leastLaw T-r) (b:=-slope (leastLaw T) (active T))
      (by grind) (by grind)
    grind

theorem nonneg_pilot {t : Rat} (h : 5/14 ≤ t) : 0 ≤ (rising t).B := by
  have hp := Rat.mul_nonneg (a:=39+3*t) (b:=14*t-5) (by grind) (by grind)
  rw [(up_affine t).2.2]
  grind

theorem rising_all_high {T : Rat} (h : 0 ≤ T) (h' : T ≤ 1) (v : Rat) :
    Online (PathLaw rising) (5/4+3*T/4) (fun _ => v) ↔
      v ≤ score (rising (leastLaw T)) 1 (active T) := by
  have rng : Range 1 T := by unfold Range; grind
  rw [exact_switch (rising_aligned T) rng]
  obtain ⟨ht,ht',hd,hd',hm,_⟩ := curve_kkt h
  constructor
  · rintro ⟨s,_,hs',hw⟩
    apply Rat.le_trans (hw _ (path_member rising (by grind) ht'))
    rcases hm with he|he
    · rw [he]
      exact mono_high _ (nonneg_pilot ht) hs'
    · rw [he]
      have h0 : (rising (5/14)).B = 0 := by decide +kernel
      unfold score; rw [h0]; grind
  · intro hv
    refine ⟨active T,hd,hd',?_⟩
    rintro _ ⟨r,_,hr,rfl⟩
    exact Rat.le_trans hv (value_floor h hr)

theorem rising_all_low {u : Rat} (h : 0 ≤ u) (h' : u ≤ 1) (v : Rat) :
    Online (PathLaw rising) (1+u/4) (fun _ => v) ↔ v ≤ 9/32 + 9*u/256 := by
  have rng : Range u 0 := by unfold Range; grind
  have c : Aligned (PathLaw rising) (1+u/4) u 0 := by
    intro q hq
    refine ⟨(rising_info hq).1,?_⟩
    obtain ⟨t,_,_,rfl⟩ := hq
    unfold budget rising
    rw [(reset_margins _ _).1]; grind
  rw [exact_switch c rng]
  constructor
  · rintro ⟨s,h0,h1,hw⟩
    have hv := hw _ (path_member (t:=1) rising (by grind) (by grind))
    have hz : s=0 := by grind
    obtain ⟨hg,ha,_⟩ := up_affine 1
    unfold score at hv
    rw [hz,hg,ha] at hv; grind
  · intro hv
    refine ⟨0,by grind,by grind,?_⟩
    rintro _ ⟨t,_,ht,rfl⟩
    have hq := Rat.mul_nonneg (a:=1-t) (b:=u) (by grind) h
    obtain ⟨hg,ha,_⟩ := up_affine t
    unfold score
    rw [hg,ha]; grind

theorem endpoints_fail :
    (4205:Rat)/24448 < 1235/7168 ∧
    score (rising (5/14)) 1 (48/191) < 1/2-4205/24448 ∧
    score (rising (1/2)) 1 (48/191) < score (rising (5/14)) 1 (48/191) := by
  decide +kernel

end RobustSwitch
