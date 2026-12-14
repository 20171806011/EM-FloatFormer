import Witness
import SignedCube

/- A continuous parameter planned before locking the name. The Lean proofs
   cover all rational parameters, budgets and scripts. -/
namespace RobustSwitch
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

def rising (t : Rat) := reset ((1+t)/4) ((1+2*t)/4)
def falling (t : Rat) := reset ((1+t)/4) ((3-2*t)/4)
def PathLaw (path : Rat → Law) (q : Law) :=
  ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ q=path t

theorem path_member {t : Rat} (f : Rat → Law) (h : 0 ≤ t) (h' : t ≤ 1) :
    PathLaw f (f t) := ⟨t,h,h',rfl⟩

theorem path_rectangle {r s : Rat} (r0 : 1/4 ≤ r) (r1 : r ≤ 1/2)
    (s0 : 1/4 ≤ s) (s1 : s ≤ 3/4) :
    Cone (reset r s) ∧ ∀ T, budget (reset r s) 1 T = 5/4+3*T/4 := by
  have hval := reset_valid (r:=r) (s:=s) (by grind) (by grind) (by grind) (by grind)
  obtain ⟨he,hc,hf⟩ := reset_margins r s
  obtain ⟨ha,hb⟩ := contrasts r s
  have hG := clean_id (reset r s)
  have hg : (reset r s).g = 9/32 := by unfold Law.g; rw [hc,hf]; grind
  have hv : (reset r s).a = 3/4 := by unfold Law.a; rw [hc,hf]; grind
  have h0 := Rat.mul_nonneg (a:=3/4-3/16*(1-r)) (b:=7*s-3+5/4) (by grind) (by grind)
  have h1 := Rat.mul_nonneg (a:=3/4-3/16*(1-r)) (b:=9/4-(7*s-3)) (by grind) (by grind)
  have hlo : -105/4096 ≤ (reset r s).B := by grind
  have hhi : (reset r s).B ≤ 189/4096 := by grind
  refine ⟨⟨hval,by rw [he]; decide +kernel,by grind,by grind,by grind,by grind,by grind,by grind,?_,?_⟩,?_⟩
  · rw [he,hg]; grind
  · rw [he,hv]; grind
  · intro T
    unfold budget; rw [he,hv]; grind

theorem rising_info {q : Law} (hq : PathLaw rising q) :
    Cone q ∧ ∀ T, budget q 1 T = 5/4+3*T/4 := by
  obtain ⟨t,h,h',rfl⟩ := hq
  unfold rising
  exact path_rectangle (by grind) (by grind) (by grind) (by grind)

theorem falling_info {q : Law} (hq : PathLaw falling q) :
    Cone q ∧ ∀ T, budget q 1 T = 5/4+3*T/4 := by
  obtain ⟨t,h,h',rfl⟩ := hq
  unfold falling
  exact path_rectangle (by grind) (by grind) (by grind) (by grind)

theorem rising_aligned (T : Rat) : Aligned (PathLaw rising) (5/4+3*T/4) 1 T := by
  intro q hq
  exact ⟨(rising_info hq).1,((rising_info hq).2 T).symm⟩

theorem falling_aligned (T : Rat) : Aligned (PathLaw falling) (5/4+3*T/4) 1 T := by
  intro q hq
  exact ⟨(falling_info hq).1,((falling_info hq).2 T).symm⟩

theorem up_affine (t : Rat) :
    (rising t).g = 9/32 ∧ (rising t).A = (27-9*t)/512 ∧
    (rising t).B = (-195+531*t+42*t*t)/8192 := by
  dsimp [rising,reset,Law.g,Law.c,Law.f,Law.A,Law.B]; grind

theorem rising_tangent (t : Rat) :
    score (rising t) 1 (48/187) = 1/2 - 1235/7168 +
      48/187*(42/8192)*(t-5/14)*(t-5/14) := by
  obtain ⟨h0,h1,h2⟩ := up_affine t
  unfold score; rw [h0,h1,h2]; grind

theorem sq (t : Rat) : 0 ≤ t*t := by
  by_cases h : 0 ≤ t
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (a:=-t) (b:=-t) (by grind) (by grind)
    grind

theorem rising_exact (v : Rat) :
    Online (PathLaw rising) (29/16) (fun _ => v) ↔ v ≤ 1/2-1235/7168 := by
  have h : Aligned (PathLaw rising) (29/16) 1 (3/4) := by
    rw [show (29:Rat)/16 = 5/4+3*(3/4)/4 by decide +kernel]
    exact rising_aligned _
  have ht := path_member (t:=5/14) rising (by decide +kernel) (by decide +kernel)
  apply robust_value (low:=rising (5/14)) (high:=rising (5/14)) (s:=48/187)
    h quarter_range (by decide +kernel) (by decide +kernel) ht ht (by decide +kernel) (by decide +kernel)
  · rintro _ ⟨t,_,_,rfl⟩
    rw [rising_tangent]
    have := sq (t-5/14)
    grind
  · exact Or.inr (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)

theorem falling_exact (v : Rat) :
    Online (PathLaw falling) (29/16) (fun _ => v) ↔ v ≤ 1/2-47/256 := by
  have h : Aligned (PathLaw falling) (29/16) 1 (3/4) := by
    rw [show (29:Rat)/16 = 5/4+3*(3/4)/4 by decide +kernel]
    exact falling_aligned _
  have ht := path_member (t:=1) falling (by decide +kernel) (by decide +kernel)
  have ht' := path_member (t:=0) falling (by decide +kernel) (by decide +kernel)
  apply robust_value (low:=falling 1) (high:=falling 0) (s:=0)
    h quarter_range (by decide +kernel) (by decide +kernel) ht ht' (by decide +kernel) (by decide +kernel)
  · rintro _ ⟨t,_,_,rfl⟩
    dsimp [score,falling,reset,Law.g,Law.c,Law.f,Law.A,Law.B]
    grind
  · exact Or.inl rfl
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)

theorem rising_regret (v : Rat) :
    Online (PathLaw rising) (29/16) (fun q => aware q 1 (3/4)-v) ↔ 36855/3129344 ≤ v := by
  have h : Aligned (PathLaw rising) (29/16) 1 (3/4) := by
    rw [show (29:Rat)/16 = 5/4+3*(3/4)/4 by decide +kernel]
    exact rising_aligned _
  have e : 195/8192*duty (3/4) (195/8192) (189/4096) = 36855/3129344 := by decide +kernel
  rw [←e]
  have l := path_member (t:=0) rising (by decide +kernel) (by decide +kernel)
  have r := path_member (t:=1) rising (by decide +kernel) (by decide +kernel)
  apply sharp_regret (low:=rising 0) (high:=rising 1) h quarter_range l r
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rintro _ ⟨t,h0,h1,rfl⟩
  have := sq t
  have := Rat.mul_nonneg (a:=1-t) (b:=t) (by grind) h0
  rw [(up_affine t).2.2]
  grind

theorem budget_monotone {K : Law → Prop} {v : Law → Rat} {c c' : Rat}
    (h : Online K c v) (hc : c ≤ c') : Online K c' v := by
  obtain ⟨s,hs,hw⟩ := h
  refine ⟨s,hs,?_⟩
  intro q hq t
  exact ⟨Rat.le_trans (hw q hq t).1 hc,(hw q hq t).2⟩

theorem rising_min (c : Rat) :
    Online (PathLaw rising) c (fun _ => 1/2-9/50) ↔ 8243/6300 ≤ c := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro small
    let T := if c ≤ 5/4 then (0 : Rat) else (4*c-5)/3
    have h0 : 0 ≤ T := by unfold T; split <;> grind
    have h1 : T < 368/4725 := by unfold T; split <;> grind
    have h2 : c ≤ 5/4+3*T/4 := by unfold T; split <;> grind
    have rng : Range 1 T := by unfold Range; grind
    have h3 := (exact_switch (rising_aligned T) rng _).mp (budget_monotone h h2)
    obtain ⟨s,_,hT,hw⟩ := h3
    have he := hw (rising 1) (path_member rising (by decide +kernel) (by decide +kernel))
    obtain ⟨hg,ha,hb⟩ := up_affine 1
    unfold score at he
    rw [hg,ha,hb] at he; grind
  · intro large
    apply budget_monotone _ large
    rw [show (8243:Rat)/6300 = 5/4+3*(368/4725)/4 by decide +kernel]
    have rng : Range 1 (368/4725) := by unfold Range; decide +kernel
    apply (exact_switch (rising_aligned _) rng _).mpr
    refine ⟨368/4725, by decide +kernel, by decide +kernel, ?_⟩
    rintro _ ⟨t,h0,h1,rfl⟩
    obtain ⟨hg,ha,hb⟩ := up_affine t
    have hsq := sq (1-t)
    unfold score
    rw [hg,ha,hb]; grind

theorem falling_never (c : Rat) :
    ¬Online (PathLaw falling) c (fun _ => 1/2-9/50) := by
  intro h
  obtain ⟨b,hb,hw⟩ := (flow_iff _ _ _).mp h
  have hv := (hw (falling 1) (path_member falling (by decide +kernel) (by decide +kernel))).2
  have upper := orb_upper (falling 1) (collapse_ok hb)
  rw [collapse_exact] at upper
  have bad : ¬((1:Rat)/2-9/50 ≤ orb (falling 1)) := by decide +kernel
  exact bad (Rat.le_trans hv upper)

def challenge {J : Type} (K : Law → Prop) (c : Rat) (hc : 0 ≤ c) (j : J) : Task (J → Bool) :=
  ⟨fun x => x j,K,fun _ => 1/2-9/50,c,hc,by intros; decide +kernel⟩

theorem names_iff {J L : Type} (K : Law → Prop) {c : Rat} (hc : 0 ≤ c)
    (enc : (J → Bool) → L) :
    Works (challenge K c hc) enc ↔
      Online K c (fun _ => 1/2-9/50) ∨ Function.Injective enc := by
  rw [flow_iff,exact_names]
  constructor
  · intro h
    by_cases no : Packed K c (fun _ => 1/2-9/50)
    · exact Or.inl no
    right
    intro x y hxy
    funext i
    exact congrFun (h x y hxy) ⟨i,no⟩
  · rintro (can|inj) x y h
    · funext i; exact False.elim (i.property can)
    · exact congrArg (keep (challenge K c hc)) (inj h)

theorem sharp_memory {J L : Type} {c : Rat} (hc : 0 ≤ c) (enc : (J → Bool) → L) :
    (Works (challenge (PathLaw rising) c hc) enc ↔
      8243/6300 ≤ c ∨ Function.Injective enc) ∧
    (Works (challenge (PathLaw falling) c hc) enc ↔ Function.Injective enc) := by
  rw [names_iff,names_iff,rising_min]
  have := falling_never c
  grind

end RobustSwitch
