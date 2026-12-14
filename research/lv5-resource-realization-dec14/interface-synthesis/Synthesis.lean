import Calendar
/- From a single fractional common inventory to feasible integral probe
   calendars with exact expected occupancy and no extra reads. -/
namespace Interface
set_option maxHeartbeats 1800000

variable {I T : Type}

structure Limits (C : Calendar I T) where
  K : Int
  mem : T → Int
  meter : T → Int
  acc : I → T → Int
  cap : ∀ t, mem t ≤ K
  zero : mem C.start = 0
  a : ∀ i t, acc i t ≤ 1

abbrev Grid (I T : Type) := I → T → Int
abbrev Plan (I T : Type) := Wire I T → Int

variable (C : Calendar I T) (L : Limits C)

structure Valid (D : Int) (f z : Grid I T) : Prop where
  initial : ∀ i, f i C.start = 0
  store : ∀ i t, 0 ≤ f i t ∧ f i t ≤ D
  read : ∀ i t, 0 ≤ z i t ∧ z i t ≤ D * L.acc i t
  mem : ∀ t, tally C.ids (fun i => f i t) ≤ D * L.mem t
  meter : ∀ t, tally C.ids (fun i => z i t) ≤ D * L.meter t
  step : ∀ i t, f i t ≤ f i (C.prev t) + z i t

def floorEdge : Wire I T → Int
  | .idle t => L.K - L.mem t
  | _ => 0

def ceilEdge [DecidableEq T] : Wire I T → Int
  | .idle _ => L.K
  | .meter t => L.meter t
  | .hold _ t => if t=C.start then 0 else 1
  | .read i t => L.acc i t
  | _ => 1

def share (f : Grid I T) (i : I) (t : T) := min (f i t) (f i (C.next t))

def loadNew (f : Grid I T) (i : I) (t : T) := f i t - share C f i (C.prev t)

def liftPlan (D : Int) (f : Grid I T) : Plan I T
  | .idle t => D * L.K - tally C.ids (fun i => f i t)
  | .meter t => tally C.ids (fun i => loadNew C f i t)
  | .read i t => loadNew C f i t
  | .hold i t => f i t
  | .keep i t => share C f i t
  | .evict i t => f i t - share C f i t

theorem tally_nonneg (g : I → Int) (h : ∀ i, 0 ≤ g i) : 0 ≤ tally C.ids g := by
  have hh := tally_mono C.ids (fun _ => 0) g h
  rwa [tally_zero C.ids _ (by simp)] at hh

variable {C L} {D : Int} {f z : Grid I T}
theorem loadNew_bounds (h : Valid C L D f z) (i : I) (t : T) :
    0 ≤ loadNew C f i t ∧ loadNew C f i t ≤ z i t := by
  have hm := h.step i t
  have hr := h.read i t
  unfold loadNew share; rw [C.np];omega

theorem lift_bounds [DecidableEq T] (h : Valid C L D f z) :
    bounds (fun e => D * floorEdge C L e) (fun e => D * ceilEdge C L e)
     (liftPlan C L D f) := by
  intro e
  cases e with
  | idle t =>
    have he := h.mem t
    have hl := tally_nonneg C (fun i => f i t) (fun i => (h.store i t).1)
    simp only [floorEdge,ceilEdge,liftPlan,Int.mul_sub];omega
  | meter t =>
    simp only [floorEdge,ceilEdge,liftPlan,Int.mul_zero]
    refine ⟨tally_nonneg C _ (fun i => (loadNew_bounds h i t).1),?_⟩
    exact Int.le_trans (tally_mono C.ids _ _ (fun i => (loadNew_bounds h i t).2)) (h.meter t)
  | read i t =>
    have he := loadNew_bounds h i t
    have hr := h.read i t
    simp only [floorEdge,ceilEdge,liftPlan,Int.mul_zero];omega
  | hold i t =>
    by_cases he : t = C.start
    · subst t; simp [floorEdge,ceilEdge,liftPlan,h.initial]
    · simpa [floorEdge,ceilEdge,liftPlan,he] using h.store i t
  | keep i t =>
    have hs := h.store i t
    have h2 := h.store i (C.next t)
    simp only [floorEdge,ceilEdge,liftPlan,share,Int.mul_zero,Int.mul_one];omega
  | evict i t =>
    have hs := h.store i t
    have h2 := h.store i (C.next t)
    simp only [floorEdge,ceilEdge,liftPlan,share,Int.mul_zero,Int.mul_one];omega

variable [DecidableEq I] [DecidableEq T]

theorem lift_balance (C : Calendar I T) (L : Limits C) (D : Int) (f : Grid I T) :
    balanced (wiring C) (liftPlan C L D f) := by
  intro v
  cases v with
  | ingress i t => rw [into_balance]; simp only [liftPlan,loadNew]; omega
  | egress i t => rw [out_balance]; simp only [liftPlan];omega
  | gate t => rw [gate_balance];simp only [liftPlan];omega
  | pool t =>
    rw [pool_balance]
    simp only [liftPlan,loadNew,tally_sub];omega

def held (F : Plan I T) (i : I) (t : T) := F (.hold i t)
def reads (F : Plan I T) (i : I) (t : T) := F (.read i t)
def load (C : Calendar I T) (F : Plan I T) (t : T) :=
  F (.idle t) + tally C.ids (fun i => F (.hold i t))

theorem constantLoad (F : Plan I T) (hb : balanced (wiring C) F) (t : T) :
    load C F C.start = load C F t := by
  apply C.chain
  intro s
  have he := hb (.pool s)
  have hr := hb (.gate s)
  rw [pool_balance] at he
  rw [gate_balance] at hr
  have h1 := tally_zero C.ids (fun i => F (.hold i (C.prev s)) -
      (F (.keep i (C.prev s)) + F (.evict i (C.prev s)))) (by
        intro i _;rw [←out_balance C F];exact hb _)
  have h2 := tally_zero C.ids (fun i => F (.read i s) +
      F (.keep i (C.prev s)) - F (.hold i s)) (by
        intro i _;rw [←into_balance C F];exact hb _)
  rw [tally_sub,tally_add] at h1 h2
  unfold load
  omega

def Whole (C : Calendar I T) (L : Limits C) (F : Plan I T) :=
  bounds (floorEdge C L) (ceilEdge C L) F ∧
  balanced (wiring C) F

theorem holds_zero (F : Plan I T) (h : Whole C L F) (i : I) : held F i C.start = 0 := by
  have hx := h.1 (.hold i C.start)
  simp only [floorEdge,ceilEdge,ite_true,held] at *
  omega

theorem anchor (F : Plan I T) (h : Whole C L F) : load C F C.start = L.K := by
  have hh := h.1 (.idle C.start)
  simp only [load,floorEdge,ceilEdge,L.zero] at *
  rw [tally_zero C.ids _ (by intro i _;exact holds_zero F h i)]
  omega

theorem projection (F : Plan I T) (h : Whole C L F) :
    Valid C L 1 (held F) (reads F) := by
  refine ⟨holds_zero F h,?_,?_,?_,?_,?_⟩
  · intro i t
    have hx := h.1 (.hold i t)
    simp only [floorEdge,ceilEdge,held] at *
    split at hx <;> omega
  · intro i t; rw [Int.one_mul];exact h.1 (.read i t)
  · intro t
    have he := (constantLoad F h.2 t).symm.trans (anchor F h)
    have hlo := (h.1 (.idle t)).1
    simp only [load,floorEdge,held,Int.one_mul] at *
    omega
  · intro t
    have hm := h.2 (.gate t)
    rw [gate_balance] at hm
    have hhi := (h.1 (.meter t)).2
    simp only [reads,ceilEdge,Int.one_mul] at *
    omega
  · intro i t
    have he := h.2 (.ingress i t)
    have hf := h.2 (.egress i (C.prev t))
    have ha := (h.1 (.evict i (C.prev t))).1
    rw [into_balance] at he
    rw [out_balance] at hf
    simp only [floorEdge,held,reads] at *
    omega

theorem synthesize (d : Nat) (h : Valid C L d f z) :
    ∃ plans : List (Plan I T), plans.length = d ∧
      (∀ F ∈ plans, Valid C L 1 (held F) (reads F)) ∧
      (∀ i t, tally plans (fun F => held F i t) = f i t) ∧
      ∀ i t, tally plans (fun F => reads F i t) ≤ z i t := by
  obtain ⟨ps,hp,hv,he⟩ := integral_layers (wiring C) (floorEdge C L)
    (ceilEdge C L) d (liftPlan C L d f) (lift_bounds h) (lift_balance C L d f)
  refine ⟨ps,hp,fun F hm => projection F (hv F hm),?_,?_⟩
  · intro i t;exact he (.hold i t)
  · intro i t;exact Int.le_trans (Int.le_of_eq (he (.read i t))) (loadNew_bounds h i t).2

omit [DecidableEq I] [DecidableEq T] in
theorem update_exists (h : Valid C L 1 f z) (i : I) (t : T)
    (hh : f i t=1) : z i t = 1 ∨ f i (C.prev t)=1 := by
  have hr := h.read i t
  have ha := L.a i t
  have hp := h.store i (C.prev t)
  have hs := h.step i t
  rw [Int.one_mul] at hr
  omega

theorem bsc_separation : 3^6 * 23^345 > (2:Nat)^1568 := by decide +kernel

end Interface
