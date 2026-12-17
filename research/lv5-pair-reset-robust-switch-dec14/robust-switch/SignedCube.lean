import Budget

/- A full two-call reduction for all exchangeable laws, without sign
   assumptions on the signed evidence contrasts. -/
namespace RobustSwitch
set_option maxHeartbeats 2200000

structure Signs where
  x : Rat
  y : Rat
  z : Rat

def Signs.ok (s : Signs) := Box s.x 1 ∧ Box s.y 1 ∧ Box s.z 1
def collapse (b : Flow) : Signs :=
  ⟨(b.x+b.y+b.uE+b.t)/2,b.z+b.uC+b.t,b.w+b.uF+b.t⟩

def payoff (q : Law) (s : Signs) := 2*q.A*s.x + q.G*s.y - q.B/2*s.z

def twice (s : Signs) : Flow :=
  ⟨1,0,1,1,0,0,0,s.x,0,s.x,s.y,s.z,0,0,0⟩

theorem twice_ok {s : Signs} (hs : s.ok) : (twice s).ok := by
  unfold Signs.ok Box at hs
  simp [twice,Flow.ok,Box]; grind

theorem twice_value (s : Signs) (q : Law) :
    adv q (twice s) = payoff q s := by
  unfold payoff adv
  simp [twice]; grind

theorem twice_cost (s : Signs) (q : Law) (h : q.valid) :
    cost q (twice s) = 2 := by
  unfold Law.valid at h
  simp [cost,twice,Law.a]; grind

theorem collapse_ok {b : Flow} (hb : b.ok) : (collapse b).ok := by
  unfold Flow.ok Box at hb
  dsimp [Signs.ok,Box,collapse]
  grind

theorem collapse_exact (b : Flow) (q : Law) : payoff q (collapse b) = adv q b := by
  unfold payoff adv; rw [clean_id]
  dsimp [collapse]; grind

theorem cube_exact {K : Law → Prop} (hk : ∀ q, K q → q.valid) (v : Law → Rat) :
    Online K 2 v ↔ ∃ s : Signs, s.ok ∧ ∀ q, K q → v q ≤ payoff q s := by
  rw [flow_iff]
  constructor
  · rintro ⟨b,hb,hw⟩
    refine ⟨collapse b,collapse_ok hb,?_⟩
    intro q hq
    rw [collapse_exact]
    exact (hw q hq).2
  · rintro ⟨s,hs,hw⟩
    refine ⟨twice s,twice_ok hs,?_⟩
    intro q hq
    rw [twice_value,twice_cost _ _ (hk q hq)]
    exact ⟨by grind,hw q hq⟩

def val (x : Rat) := if x ≤ 0 then -x else x
def pole (x : Rat) : Rat := if x ≤ 0 then -1 else 1

def orb (q : Law) := 2*val q.A + val q.G + val q.B/2
def opt (q : Law) : Signs := ⟨pole q.A,pole q.G,-pole q.B⟩

theorem pole_ok (x : Rat) : Box (pole x) 1 := by
  unfold Box pole; split <;> grind

theorem pole_val (x : Rat) : x*pole x = val x := by
  unfold pole val; split <;> grind

theorem val_upper {x s : Rat} (h : Box s 1) : x*s ≤ val x := by
  unfold Box at h
  unfold val; split
  · have := Rat.mul_nonneg (a:=-x) (b:=s+1) (by grind) (by grind)
    grind
  · have := Rat.mul_nonneg (a:=x) (b:=1-s) (by grind) (by grind)
    grind

theorem orb_upper (q : Law) {s : Signs} (h : s.ok) : payoff q s ≤ orb q := by
  have hx := val_upper (x:=q.A) h.1
  have hy := val_upper (x:=q.G) h.2.1
  have hz := val_upper (x:=q.B) (box_neg h.2.2)
  unfold payoff orb; grind

theorem orb_attained (q : Law) : (opt q).ok ∧ payoff q (opt q) = orb q := by
  refine ⟨⟨pole_ok _,pole_ok _,box_neg (pole_ok _)⟩,?_⟩
  have h1 := pole_val q.A
  have h2 := pole_val q.B
  have h3 := pole_val q.G
  dsimp [payoff,opt,orb]; grind

theorem full_singleton {q : Law} (hq : q.valid) (w : Rat) :
    Online (fun r => r=q) 2 (fun _ => w) ↔ w ≤ orb q := by
  rw [cube_exact (K:=fun r => r=q) (by rintro _ rfl; exact hq)]
  constructor
  · rintro ⟨s,hs,h⟩
    exact Rat.le_trans (h q rfl) (orb_upper _ hs)
  · intro h
    refine ⟨opt q,(orb_attained q).1,?_⟩
    intro r hr
    subst r
    rw [(orb_attained q).2]; exact h

theorem full_threshold {K : Law → Prop} (hk : ∀ q, K q → q.valid ∧ 0 ≤ q.A ∧ 0 ≤ q.G)
    (v : Law → Rat) :
    Online K 2 v ↔ ∃ s : Rat, 0 ≤ s ∧ s ≤ 1 ∧ ∀ q, K q → v q ≤ score q 1 s := by
  rw [cube_exact (fun q hq => (hk q hq).1)]
  constructor
  · rintro ⟨z,hz,h⟩
    unfold Signs.ok Box at hz
    refine ⟨(1-z.z)/2,by grind,by grind,?_⟩
    intro q hq
    obtain ⟨_,ha,hg⟩ := hk q hq
    have hx := Rat.mul_nonneg (a:=q.A) (b:=1-z.x) ha (by grind)
    have hy := Rat.mul_nonneg (a:=q.G) (b:=1-z.y) hg (by grind)
    apply Rat.le_trans (h q hq)
    have hid := clean_id q
    unfold score payoff
    grind
  · rintro ⟨s,hs,hs',h⟩
    refine ⟨⟨1,1,1-2*s⟩,by dsimp [Signs.ok,Box]; grind,?_⟩
    intro q hq
    apply Rat.le_trans (h q hq)
    have hid := clean_id q
    dsimp [score,payoff]; grind

theorem contrasts_necessary {q r : Law} (h : q.g=r.g)
    (equal : ∀ f : Flow, f.ok → adv q f = adv r f) :
    q.A = r.A ∧ q.B = r.B := by
  have rng : Range 1 1 := by unfold Range; grind
  have h1 := equal (rule 1 0) (rule_ok rng (by grind) (by grind))
  have h2 := equal (rule 1 1) (rule_ok rng (by grind) (by grind))
  rw [rule_adv,rule_adv] at h1 h2
  unfold score at h1 h2
  grind

end RobustSwitch
