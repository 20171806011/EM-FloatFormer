import Std

/-! Logical limits of cross-device evidence. The first model has a shared scalar
signal and separate additive distortions on source and target. The second model
observes noise-free target reference amplitudes on selected integer grid sites. -/
namespace M9.Limits

structure World where
  signal : Int
  sourceDist : Nat → Int
  targetDist : Int  -- constant over the repeated target captures

def sourceTrace (w : World) (t : Nat) : Int := w.signal + w.sourceDist t

def targetPassive (w : World) : Int := w.signal + w.targetDist

def transcript (w : World) := (sourceTrace w, targetPassive w)

/-- With O=v=1 and R>0, the U5 strict cone comparison with the true budget B
reduces to B<R. In this constant-device model B is the absolute distortion. -/
def sharpGate (R : Nat) (w : World) : Prop := w.targetDist.natAbs < R

/-- Fits a complete source history, with a specified shared signal and constant
unlinked target distortion. Source distortion is allowed to vary with capture. -/
def realize (s : Nat → Int) (theta delta : Int) : World :=
  ⟨theta, fun t => s t - theta, delta⟩

theorem realized_source (s : Nat → Int) (theta delta : Int) :
    sourceTrace (realize s theta delta) = s := by
  funext t
  change theta + (s t - theta) = s t
  omega

/-- Both worlds have signal magnitude at most R and the same complete source
trace and target reading. The common target reading admits an exact bounded
signal-only fit (zero residual), yet the strict oracle cone decisions differ. -/
theorem passive_pair (s : Nat → Int) {R : Nat} (pos : 0 < R) :
    let a := realize s R 0
    let b := realize s 0 R
    a.signal.natAbs ≤ R ∧ b.signal.natAbs ≤ R ∧
    transcript a = transcript b ∧
    (∃ fit : Int, fit.natAbs ≤ R ∧ targetPassive a - fit = 0) ∧
    sharpGate R a ∧ ¬ sharpGate R b := by
  dsimp only
  refine ⟨by simp [realize], by simp [realize], ?_, ?_, ?_, ?_⟩
  · unfold transcript
    rw [realized_source, realized_source]
    simp [targetPassive, realize]
  · exact ⟨R, by simp, by simp [targetPassive, realize]⟩
  · simpa [sharpGate, realize] using pos
  · simp [sharpGate, realize]

/-- No decision on this transcript recovers the oracle gate on every world. -/
theorem passive_gate_impossible {R : Nat} (pos : 0 < R) :
    ¬ ∃ decideGate : ((Nat → Int) × Int) → Prop,
      ∀ w : World, w.signal.natAbs ≤ R → (decideGate (transcript w) ↔ sharpGate R w) := by
  rintro ⟨D, correct⟩
  obtain ⟨ha, hb, same, _, yes, no⟩ := passive_pair (fun _ => 0) pos
  have claim := (correct _ ha).mpr yes
  rw [same] at claim
  exact no ((correct _ hb).mp claim)

/-- The ambiguity with a bounded signal does allow a conservative passive upper
budget. This statement distinguishes it from the source-only obstruction. -/
theorem passive_upper {R : Nat} (w : World) (h : w.signal.natAbs ≤ R) :
    w.targetDist.natAbs ≤ (targetPassive w).natAbs + R := by
  have eq : w.targetDist = targetPassive w - w.signal := by unfold targetPassive; omega
  calc
    w.targetDist.natAbs = (targetPassive w - w.signal).natAbs := congrArg Int.natAbs eq
    _ ≤ (targetPassive w).natAbs + w.signal.natAbs := Int.natAbs_sub_le _ _
    _ ≤ (targetPassive w).natAbs + R := Nat.add_le_add_left h _

/-- Even an entire source trace admits every constant target amplitude if there
is no target observation and no inter-device coupling. The shared signal stays 0. -/
theorem source_only_any_amplitude (s : Nat → Int) (height : Nat) :
    ∃ w : World, w.signal = 0 ∧ sourceTrace w = s ∧ w.targetDist.natAbs = height :=
  ⟨realize s 0 height, rfl, realized_source _ _ _, rfl⟩

/-- Ordinary integer grid distance for natural coordinates. -/
def gridDist (x y : Nat) := (x - y) + (y - x)

def gridLip (H L : Nat) (f : Nat → Nat) :=
  ∀ x ≤ H, ∀ y ≤ H, f x ≤ f y + L * gridDist x y

def spike (site height x : Nat) : Nat := if x = site then height else 0

theorem spike_lipschitz (H site height : Nat) : gridLip H height (spike site height) := by
  intro x _ y _
  by_cases hx : x = site <;> by_cases hy : y = site
  · simp [spike, hx, hy]
  · have hd : 0 < gridDist x y := by unfold gridDist; omega
    simpa [spike, hx, hy] using Nat.le_mul_of_pos_right height hd
  · simp [spike, hx]
  · simp [spike, hx]

/-- On every incomplete design a single zero transcript permits arbitrary peak
height; each witness has its own finite Lipschitz constant, namely that height. -/
theorem spike_same_readings (H : Nat) (probes : List Nat) (site height : Nat)
    (miss : site ∉ probes) :
    gridLip H height (spike site height) ∧
    probes.map (spike site height) = probes.map (fun _ => 0) ∧
    spike site height site = height := by
  refine ⟨spike_lipschitz _ _ _, ?_, by simp [spike]⟩
  apply List.map_congr_left
  intro x hx
  have hne : x ≠ site := fun eq => miss (eq ▸ hx)
  simp [spike, hne]

/-- A finite budget computed from target reference readings and valid for every
device that is individually Lipschitz on the in-band grid [0,H]. -/
def canBound (H : Nat) (probes : List Nat) : Prop :=
  ∃ B : List Nat → Nat, ∀ f : Nat → Nat, (∃ L, gridLip H L f) →
    ∀ x ≤ H, f x ≤ B (probes.map f)

/-- Full site coverage is necessary and sufficient when L lacks a shared upper
bound. This includes empty probe lists, repeated sites and off-grid probes. -/
theorem unknown_rate_iff_census (H : Nat) (probes : List Nat) :
    canBound H probes ↔ ∀ x ≤ H, x ∈ probes := by
  constructor
  · rintro ⟨B, correct⟩ x hx
    by_cases seen : x ∈ probes
    · exact seen
    exfalso
    let b := B (probes.map (fun _ => 0))
    obtain ⟨lip, same, peak⟩ := spike_same_readings H probes x (b+1) seen
    have small := correct _ ⟨_, lip⟩ x hx
    rw [peak, same] at small
    exact Nat.not_succ_le_self b small
  · intro allSeen
    refine ⟨fun ys => (0 :: ys).max (by simp), ?_⟩
    intro f _ x hx
    exact List.le_max_of_mem (List.mem_cons_of_mem _ (List.mem_map_of_mem (allSeen x hx)))

#print axioms realized_source
#print axioms passive_pair
#print axioms passive_gate_impossible
#print axioms passive_upper
#print axioms source_only_any_amplitude
#print axioms spike_lipschitz
#print axioms spike_same_readings
#print axioms unknown_rate_iff_census

end M9.Limits
