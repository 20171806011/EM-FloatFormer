import Calendar
import Auto
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace Marginal

variable {p : ℕ} {s t u v x y η a : ℝ}

theorem root_exists (hp : 0 < p) (hs : 0 < s) :
    ∃ x : ℝ, 0 < x ∧ s*x^p = 1 := by
  have hv : 0 < 1/s := by positivity
  let v := 1/s + 1
  have hv1 : 1 ≤ v := by unfold v; linarith
  have hf : Continuous (fun x : ℝ => x^p) := continuous_id.pow p
  have w : 1/s ∈ Set.Icc ((0:ℝ)^p) (v^p) := by
    rw [zero_pow hp.ne']
    exact ⟨hv.le,(show 1/s ≤ v by unfold v; linarith).trans (le_self_pow₀ hv1 hp.ne')⟩
  obtain ⟨x,h,q⟩ := intermediate_value_Icc (show 0 ≤ v by linarith) hf.continuousOn w
  change x^p = 1/s at q
  have e : x ≠ 0 := by
    intro bad
    rw [bad,zero_pow hp.ne'] at q
    linarith
  exact ⟨x,lt_of_le_of_ne h.1 e.symm,by rw [q]; field_simp⟩

def phi (p : ℕ) (s : ℝ) :=
  if h : 0 < p ∧ 0 < s then Classical.choose (root_exists h.1 h.2) else 1

theorem phi_pos (p : ℕ) (s : ℝ) : 0 < phi p s := by
  unfold phi
  split
  · exact (Classical.choose_spec (root_exists ‹_ ∧ _›.1 ‹_ ∧ _›.2)).1
  exact zero_lt_one

theorem phi_law (hp : 0 < p) (hs : 0 < s) : s * phi p s ^ p = 1 := by
  rw [phi,dite_eq_left (And.intro hp hs)]
  exact (Classical.choose_spec (root_exists hp hs)).2

theorem phi_anti (hp : 0 < p) (hs : 0 < s) (st : s ≤ t) :
    phi p t ≤ phi p s :=
  (age_shift hp hs (phi_pos _ _) (phi_pos _ _) st
    (phi_law hp hs) (phi_law hp (hs.trans_le st))).1

theorem phi_one (hp : 0 < p) : phi p 1 = 1 := by
  have e := phi_law hp (show (0:ℝ) < 1 from zero_lt_one)
  rw [one_mul] at e
  exact le_antisymm
    (le_of_pow_le_pow_left₀ hp.ne' zero_le_one (by rw [e,one_pow]))
    (le_of_pow_le_pow_left₀ hp.ne' (phi_pos _ _).le (by rw [one_pow,e]))

theorem phi_cap (hp : 0 < p) (hs : 1 ≤ s) : phi p s ≤ 1 :=
  (phi_anti hp zero_lt_one hs).trans_eq (phi_one hp)

def invAge (p : ℕ) (x : ℝ) := 1/x^p
theorem inv_pos (p : ℕ) (hx : 0 < x) : 0 < invAge p x := by unfold invAge; positivity

theorem inv_anti (p : ℕ) (hx : 0 < x) (h : x ≤ y) : invAge p y ≤ invAge p x :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hx.le h _)

theorem inv_cap (p : ℕ) (hx : 0 < x) (x1 : x ≤ 1) : 1 ≤ invAge p x := by
  simpa [invAge] using inv_anti p hx x1

theorem inv_phi (hp : 0 < p) (hs : 0 < s) : invAge p (phi p s) = s := by
  rw [invAge,div_eq_iff (pow_pos (phi_pos _ _) _).ne']
  exact (phi_law hp hs).symm

theorem phi_inv (hp : 0 < p) (hx : 0 < x) : phi p (invAge p x) = x := by
  have e : (phi p (invAge p x))^p = x^p := by
    apply mul_left_cancel₀ (inv_pos p hx).ne'
    rw [phi_law hp (inv_pos p hx)]
    unfold invAge
    field_simp
  exact le_antisymm (le_of_pow_le_pow_left₀ hp.ne' hx.le e.le)
    (le_of_pow_le_pow_left₀ hp.ne' (phi_pos _ _).le e.ge)

def glide (p : ℕ) (a x : ℝ) := phi p (invAge p x + a)
def loadAt (p : ℕ) (c x : ℝ) := phi p (1/(x^p/2+c))

def system (p : ℕ) (η : ℝ) : Input → ℝ → ℝ
  | .idle => glide p 1
  | .more => glide p (1+η)
  | .lo => loadAt p (1/4)
  | .hi => loadAt p (1/2)

theorem physical_rule (hp : 0 < p) (he : 0 ≤ η) (w : Word) (i : Input) :
    phi p (age η (i::w)) = system p η i (phi p (age η w)) := by
  have h := zero_lt_one.trans_le (age_one η he w)
  have z : (phi p (age η w))^p = 1/age η w := by
    rw [eq_div_iff h.ne',mul_comm]
    exact phi_law hp h
  cases i with
  | idle => rw [age,system,glide,inv_phi hp h]
  | more => rw [age,system,glide,inv_phi hp h,add_assoc]
  | lo => rw [age,system,loadAt,z]; congr 1; field_simp; ring
  | hi => rw [age,system,loadAt,z]; congr 1; field_simp

end Marginal
#print axioms Marginal.root_exists
#print axioms Marginal.phi_pos
#print axioms Marginal.phi_law
#print axioms Marginal.phi_anti
#print axioms Marginal.phi_one
#print axioms Marginal.phi_cap
#print axioms Marginal.inv_pos
#print axioms Marginal.inv_anti
#print axioms Marginal.inv_cap
#print axioms Marginal.inv_phi
#print axioms Marginal.phi_inv
#print axioms Marginal.physical_rule
