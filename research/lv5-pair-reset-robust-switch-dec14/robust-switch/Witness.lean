import Regret
import Memory

/- Exact rational witnesses; no measured sensor data. -/
namespace RobustSwitch
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

/-- Erasure flag persists with probability r. Independently, the
    unobserved sign flag persists with probability s. -/
def reset (r s : Rat) : Law :=
  let t := 3/16 * (1-r)
  let l := (3/4-t)*7/64*(1-s)
  ⟨1/4-t,7*t/8,t/8,21/32-7*t/8-l,l,3/32-t/8-l⟩

theorem reset_margins (r s : Rat) :
    (reset r s).e = 1/4 ∧ (reset r s).c = 21/32 ∧ (reset r s).f = 3/32 := by
  dsimp [Law.e,Law.c,Law.f,reset]; grind

theorem reset_valid {r s : Rat} (r0 : 0 ≤ r) (r1 : r ≤ 1)
    (s0 : 0 ≤ s) (s1 : s ≤ 1) : (reset r s).valid := by
  obtain ⟨he,hc,hf⟩ := reset_margins r s
  unfold Law.valid
  rw [he,hc,hf]
  have h := Rat.mul_nonneg (a:=3/4-3/16*(1-r)) (b:=1-s) (by grind) (by grind)
  have h' := Rat.mul_nonneg (a:=3/4-3/16*(1-r)) (b:=s) (by grind) s0
  dsimp [reset]; grind

theorem contrasts (r s : Rat) :
    (reset r s).A = 9/128*(1-r) ∧
    (reset r s).B = (3/4-3/16*(1-r))*(7*s-3)/32 := by
  dsimp [reset,Law.A,Law.B]; grind

theorem sticky_sign {r s : Rat} (h : 0 ≤ r) :
    0 < (reset r s).B ↔ 3/7 < s := by
  rw [(contrasts r s).2]
  have h1 : 0 < 3/4-3/16*(1-r) := by grind
  constructor
  · intro hm
    apply Classical.byContradiction
    intro hn
    have h2 := Rat.mul_nonneg (a:=3/4-3/16*(1-r)) (b:=3-7*s)
      (Rat.le_of_lt h1) (by grind)
    grind
  · intro hm
    have h2 := Rat.mul_pos (a:=3/4-3/16*(1-r)) (b:=7*s-3) h1 (by grind)
    grind

theorem reset_summary (r s : Rat) :
    (reset r s).A = 3/8*(1/4-(reset r s).ee) ∧
    (reset r s).B = (reset r s).H - 29/32 + 15/8*(1/4-(reset r s).ee) := by
  dsimp [reset,Law.A,Law.B,Law.H]; grind

theorem reset_recover {r s r' s' : Rat}
    (h : (reset r s).H=(reset r' s').H) (e : (reset r s).ee=(reset r' s').ee)
    (b : Flow) :
    adv (reset r s) b = adv (reset r' s') b ∧ cost (reset r s) b = cost (reset r' s') b := by
  obtain ⟨ha,hb⟩ := reset_summary r s
  obtain ⟨ha',hb'⟩ := reset_summary r' s'
  obtain ⟨he,hc,hf⟩ := reset_margins r s
  obtain ⟨he',hc',hf'⟩ := reset_margins r' s'
  exact same_contrasts (he.trans he'.symm) (hc.trans hc'.symm) (hf.trans hf'.symm)
    (by grind) (by grind) b

def one := reset (31/75) (33/112)
def two := reset (23/75) (123/217)

theorem same_H_opposite :
    one.H = 109/160 ∧ two.H = one.H ∧
    one.A = 33/800 ∧ two.A = 39/800 ∧ one.B = -3/160 ∧ two.B = 3/160 ∧
    1/2 - aware one 1 1 = 71/400 ∧ 1/2 - aware two 1 1 = 121/800 := by decide +kernel

def qA : Law := ⟨208/1600,176/1600,16/1600,811/1600,63/1600,71/1600⟩
def qB : Law := ⟨208/1600,160/1600,32/1600,827/1600,63/1600,55/1600⟩

theorem stronger_collision :
    qA.e = qB.e ∧ qA.c = qB.c ∧ qA.f = qB.f ∧
    qA.H=109/160 ∧ qB.H=qA.H ∧ qA.ee=qB.ee ∧ qA.cf=qB.cf ∧
    qA.A=1/20 ∧ qB.A=1/25 ∧ qA.B=1/200 ∧ qB.B= -1/200 ∧
    1/2-aware qA 1 1 = 131/800 ∧ 1/2-aware qB 1 1 = 143/800 := by decide +kernel

theorem examples_cone : Cone one ∧ Cone two ∧ Cone qA ∧ Cone qB := by
  refine ⟨?_,?_,?_,?_⟩ <;> constructor <;> try decide +kernel
  all_goals unfold Law.valid; decide +kernel

def minus := reset (1/4) (1/4)
def plus := reset (1/2) (3/4)
def otherMinus := reset (1/2) (1/4)
def otherPlus := reset (1/4) (3/4)

def pair (x y q : Law) := q=x ∨ q=y
def together := pair minus plus
def apart := pair otherMinus otherPlus

theorem quarter_range : Range 1 (3/4) := by unfold Range; decide +kernel

theorem aligned_pair : Aligned together (29/16) 1 (3/4) := by
  intro q h
  rcases h with rfl | rfl
  all_goals refine ⟨?_,by decide +kernel⟩
  all_goals constructor <;> try decide +kernel
  all_goals unfold Law.valid; decide +kernel

theorem aligned_apart : Aligned apart (29/16) 1 (3/4) := by
  intro q h
  rcases h with rfl | rfl
  all_goals refine ⟨?_,by decide +kernel⟩
  all_goals constructor <;> try decide +kernel
  all_goals unfold Law.valid; decide +kernel

theorem together_exact (v : Rat) :
    Online together (29/16) (fun _ => v) ↔ v ≤ 1/2 - 4205/24448 := by
  apply robust_value (low:=minus) (high:=plus) (s:=48/191) aligned_pair quarter_range
    (by decide +kernel) (by decide +kernel) (Or.inl rfl) (Or.inr rfl) (by decide +kernel) (by decide +kernel)
  · rintro _ (rfl|rfl) <;> decide +kernel
  · exact Or.inr (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)

theorem apart_exact (v : Rat) :
    Online apart (29/16) (fun _ => v) ↔ v ≤ 1/2 - 47/256 := by
  apply robust_value (low:=otherMinus) (high:=otherPlus) (s:=0) aligned_apart quarter_range
    (by decide +kernel) (by decide +kernel) (Or.inl rfl) (Or.inr rfl) (by decide +kernel) (by decide +kernel)
  · rintro _ (rfl|rfl) <;> decide +kernel
  · exact Or.inl rfl
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)

theorem paired_regret (v : Rat) :
    Online together (29/16) (fun q => aware q 1 (3/4)-v) ↔ 36855/3129344 ≤ v := by
  have h : 195/8192 * duty (3/4) (195/8192) (189/4096) = 36855/3129344 := by decide +kernel
  rw [←h]
  apply sharp_regret (low:=minus) (high:=plus) aligned_pair quarter_range
    (Or.inl rfl) (Or.inr rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rintro _ (rfl|rfl) <;> decide +kernel

theorem two_duties :
    duty (3/4) (195/8192) (189/4096) = 189/382 ∧
    budget minus 1 (48/191) = 1099/764 ∧ budget plus 1 (48/191) = 1099/764 ∧
    budget minus 1 (189/382) = 2477/1528 ∧ budget plus 1 (189/382) = 2477/1528 := by decide +kernel

def late {J : Type} (K : Law → Prop) (j : J) : Task (J → Bool) :=
  ⟨fun x => x j,K,fun _ => 1/2-9/50,29/16,by decide +kernel,by intros; decide +kernel⟩

theorem switch_memory (J : Type) :
    Works (late together) (fun _ : J → Bool => ()) ∧
    ∀ (L : Type) (enc : (J → Bool) → L), Works (late apart) enc ↔ Function.Injective enc := by
  have can : Packed together (29/16) (fun _ => 1/2-9/50) :=
    (flow_iff _ _ _).mp ((together_exact _).mpr (by decide +kernel))
  have cannot : ¬Packed apart (29/16) (fun _ => 1/2-9/50) := by
    intro h
    have h1 := (apart_exact _).mp ((flow_iff _ _ _).mpr h)
    have h2 : ¬((1:Rat)/2 - 9/50 ≤ 1/2 - 47/256) := by decide +kernel
    exact h2 h1
  constructor
  · apply realize_all
    intro x y _
    funext i
    exact False.elim (i.property can)
  · intro L enc
    rw [exact_names]
    constructor
    · intro h x y he
      funext j
      exact congrFun (h x y he) ⟨j,cannot⟩
    · intro h x y he
      exact congrArg (keep (late apart)) (h he)

end RobustSwitch
