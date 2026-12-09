import Std
namespace HostEvidence

inductive Input where
  | full (physical nuisance status : Bool)
  | statusOnly (status : Bool)
  | erased
  deriving DecidableEq

def physicalHost : Input → Bool
  | .full p _ _ => p
  | _ => false

def proxyHost : Input → Bool
  | .full _ n _ => n
  | _ => false

def gatedHost : Input → Bool
  | .full p n s => if s then n else p
  | _ => false

/-- With p=n on every donor recording, every old coordinate-block replacement
preserves p=n even though its status comes from the receiver recording. -/
def legacy (receiver donor : Bool) : List Input :=
  [.full receiver receiver receiver, .full donor donor receiver, .statusOnly receiver, .erased]

theorem all_legacy_predictions (receiver donor : Bool) :
    (legacy receiver donor).map physicalHost = (legacy receiver donor).map proxyHost ∧
    (legacy receiver donor).map physicalHost = (legacy receiver donor).map gatedHost := by
  cases receiver <;> cases donor <;> decide

theorem legacy_outputs_exact (receiver donor : Bool) :
    (legacy receiver donor).map physicalHost = [receiver,donor,false,false] := by
  cases receiver <;> cases donor <;> decide

theorem valid_physical_flip (n s : Bool) :
    physicalHost (.full false n s) = false ∧ physicalHost (.full true n s) = true ∧
    proxyHost (.full false n s) = proxyHost (.full true n s) := by
  cases n <;> cases s <;> decide

theorem cue_gate (n : Bool) :
    gatedHost (.full false n false) ≠ gatedHost (.full true n false) ∧
    gatedHost (.full false n true) = gatedHost (.full true n true) := by
  cases n <;> decide

theorem proxy_N_flip (p s : Bool) :
    proxyHost (.full p false s) ≠ proxyHost (.full p true s) ∧
    physicalHost (.full p false s) = physicalHost (.full p true s) := by
  cases p <;> cases s <;> decide

def val (b : Bool) : Int := if b then 1 else 0
def interaction (f : Nat → Bool) : Int := val (f 3)-val (f 2)-val (f 1)+val (f 0)

/-- Every factorial cell has a nonzero interaction coefficient, so observing
the three others cannot identify the contrast in an unrestricted finite host. -/
theorem every_cell_necessary (j : Nat) (hj : j<4) :
    ∃ f g : Nat → Bool, (∀ i, i≠j → f i=g i) ∧ interaction f ≠ interaction g := by
  refine ⟨fun _ => false, fun i => i==j, ?_, ?_⟩
  · intro i hi
    simpa using hi
  · have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases h with h|h|h|h <;> subst j <;> decide

/-- Count identity: 2N times balanced accuracy minus N equals the
matched increase in positive responses. -/
theorem balanced_pair_count (a00 a01 a10 a11 : Int) :
    (a00 + 2*a01 + a11) - (a00+a01+a10+a11) =
      (a01+a11)-(a10+a11) := by omega

theorem paired_correct_bounds (a00 a01 a10 a11 : Int) (h00 : 0≤a00)
    (h01 : 0≤a01) (h10 : 0≤a10) (h11 : 0≤a11) :
    max 0 ((a01+a11)-(a10+a11))≤a01 ∧ a01≤min (a00+a01) (a01+a11) := by omega

/-- An unobserved Bernoulli mean varying in [0,1] contributes exactly this
single-term identification interval to a linear contrast. -/
theorem missing_term_bounds (w p d : Int) (hp : 0≤p ∧ p≤d) :
    min 0 (w*d) ≤ w*p ∧ w*p ≤ max 0 (w*d) := by
  by_cases hn : 0≤w
  · have h1 := Int.mul_nonneg hn hp.1
    have h2 := Int.mul_le_mul_of_nonneg_left hp.2 hn
    omega
  · have h1 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega : w≤0) hp.1
    have h2 := Int.mul_le_mul_of_nonpos_left (by omega : w≤0) hp.2
    omega

#print axioms all_legacy_predictions
#print axioms legacy_outputs_exact
#print axioms valid_physical_flip
#print axioms cue_gate
#print axioms proxy_N_flip
#print axioms every_cell_necessary
#print axioms balanced_pair_count
#print axioms paired_correct_bounds
#print axioms missing_term_bounds
end HostEvidence
