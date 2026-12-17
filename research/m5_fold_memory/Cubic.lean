import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Deterministic, bounded-noise M5 experiment on disjoint real intervals.
The arbitrary encoder sees the complete noisy first reading. The action is
chosen from its message and a late query; the decoder sees only those two and
the new scalar reading. Risk below means worst-case squared error. -/
noncomputable section

namespace M5Cubic

variable {I Q A M : Type}

/-- Local readout, with a stable linear channel on the declared good sites. -/
def response (good : Prop) (u : ℝ) : ℝ := by
  classical
  exact if good then u else u^3

def pre (c u : ℝ) : ℝ := c + u^2

def post (c : ℝ) (good : Prop) (u : ℝ) : ℝ := c + response good u

/-- A scalar may be any distance at most s from the mean. -/
def Fits (s y μ : ℝ) : Prop := |y - μ| ≤ s

/-- Distinct centers have a guard interval. The advertised centers 4i satisfy it. -/
def Separated (center : I → ℝ) : Prop := ∀ i j, i ≠ j → 4 ≤ |center i - center j|

theorem nat_centers_separated : Separated (fun i : ℕ => (4:ℝ) * i) := by
  intro i j hij
  have direction : ∀ (a b : ℕ), a < b → (4:ℝ) ≤ 4 * b - 4 * a := by
    intro a b h
    have hab : (a:ℝ) + 1 ≤ (b:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    linarith
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact (direction _ _ h).trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · exact (direction _ _ h).trans (le_abs_self _)

theorem fin_centers_separated (n : ℕ) :
    Separated (fun i : Fin n => (4:ℝ) * (i.val:ℝ)) := by
  intro i j h
  exact nat_centers_separated i.val j.val (fun he => h (Fin.ext he))

/-- The radius s is shared by both scalar observations. -/
def RiskBound (center : I → ℝ) (good : I → Q → A → Prop)
    (enc : ℝ → M) (menu : M → Q → A) (dec : M → Q → ℝ → ℝ) (s B : ℝ) : Prop :=
  ∀ i u z, |u| ≤ 1 → Fits s z (pre (center i) u) →
    ∀ q y, Fits s y (post (center i) (good i q (menu (enc z) q)) u) →
      (dec (enc z) q y - (center i + u))^2 ≤ B

theorem cubic_one_sided {u v d : ℝ} (hd : 0 ≤ d) (h : v^3-u^3 ≤ 2*d^3) :
    v - u ≤ 2*d := by
  by_cases hdir : u ≤ v
  · have hprod := mul_nonneg (sub_nonneg.mpr hdir) (sq_nonneg (u+v))
    have hc : (v-u)^3 ≤ (2*d)^3 := by nlinarith only [h, hprod]
    exact le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by linarith) hc
  · linarith

/-- If two cubic states explain a common reading, their separation is at most
2d at noise radius d³. The identity uses 4(u²+uv+v²)−(u−v)²=3(u+v)². -/
theorem cubic_modulus {u v d : ℝ} (hd : 0 ≤ d) (h : |v^3-u^3| ≤ 2*d^3) :
    |v-u| ≤ 2*d := by
  obtain ⟨hl, hr⟩ := abs_le.mp h
  apply abs_le.mpr
  constructor
  · have h' := cubic_one_sided (u:=v) (v:=u) hd (by linarith)
    linarith
  · exact cubic_one_sided hd hr

theorem common_mean_gap {s y c u v : ℝ} (hu : Fits s y (c+u)) (hv : Fits s y (c+v)) :
    |v-u| ≤ 2*s := by
  obtain ⟨hl, hr⟩ := abs_le.mp hu
  obtain ⟨hl', hr'⟩ := abs_le.mp hv
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem unit_pow {u : ℝ} (hu : |u| ≤ 1) (n : ℕ) : |u^n| ≤ 1 := by
  rw [abs_pow]
  simpa using pow_le_pow_left₀ (abs_nonneg u) hu n

private theorem cube_le_self {t : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) : t^3 ≤ t := by
  have hn := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr h1)) (by linarith : 0 ≤ 1+t)
  nlinarith only [hn]

private theorem resp_unit (g : Prop) {u : ℝ} (hu : |u| ≤ 1) : |response g u| ≤ 1 := by
  classical
  by_cases hg : g
  · simpa [response, hg] using hu
  · simpa [response, hg] using unit_pow hu 3

private theorem near_header {s y c r : ℝ} (hf : Fits s y (c+r)) (h : |r| ≤ 1) :
    |y-c| ≤ s+1 := by
  obtain ⟨hl,hr⟩ := abs_le.mp hf
  obtain ⟨hl',hr'⟩ := abs_le.mp h
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem unique_header {center : I → ℝ} (hsites : Separated center)
    {i j : I} {s y : ℝ} (hs : s < 1) (hi : |y-center i| ≤ s+1)
    (hj : |y-center j| ≤ s+1) : i = j := by
  by_contra hne
  have hgap := hsites _ _ hne
  obtain ⟨hl,hr⟩ := abs_le.mp hi
  obtain ⟨hl',hr'⟩ := abs_le.mp hj
  have h' : |center i-center j| < 4 := abs_lt.mpr ⟨by linarith, by linarith⟩
  exact (not_lt_of_ge hgap) h'

/-- Exact sheet identification from the noisy initial scalar. -/
theorem first_sheet {center : I → ℝ} [Nonempty I] (hsites : Separated center)
    {s : ℝ} (hs : s < 1) :
    ∃ identify : ℝ → I, ∀ i u z, |u| ≤ 1 → Fits s z (pre (center i) u) →
      identify z = i := by
  classical
  let supports := fun z i => |z-center i| ≤ s+1
  let identify := fun z => if h : ∃ i, supports z i then h.choose else Classical.arbitrary I
  refine ⟨identify, ?_⟩
  intro i u z hu hz
  have hi : supports z i := near_header hz (unit_pow hu 2)
  have hx : ∃ j, supports z j := ⟨i,hi⟩
  simpa only [identify, dite_eq_left hx] using unique_header hsites hs hx.choose_spec hi

/-- A single label assigned to each sheet must supply good actions for ALL
queries. A cover gives a concrete decoder: return the second observed scalar. -/
theorem covered_upper {center : I → ℝ} [Nonempty I] (hsites : Separated center)
    {good : I → Q → A → Prop} {menu : M → Q → A} (label : I → M)
    (hcover : ∀ i q, good i q (menu (label i) q)) {s : ℝ} (hs : s < 1) :
    ∃ enc : ℝ → M, RiskBound center good enc menu (fun _ _ y => y) s (s^2) := by
  obtain ⟨identify, hi⟩ := first_sheet hsites hs
  refine ⟨fun z => label (identify z), ?_⟩
  intro i u z hu hz q y hy
  change Fits s y (post (center i) (good i q (menu (label (identify z)) q)) u) at hy
  rw [hi i u z hu hz] at hy
  simp only [post, response, ite_eq_left (hcover i q), Fits] at hy
  have hb := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rwa [sq_abs] at hb

/-- Scalar targets that can explain the second read, conditional on the
actual action. This larger set even forgets restrictions imposed by the
message, so its diameter bound applies to the full protocol. -/
def feasible (center : I → ℝ) (good : I → Q → A → Prop)
    (q : Q) (a : A) (s y : ℝ) : Set ℝ :=
  {x | ∃ i u, |u| ≤ 1 ∧ Fits s y (post (center i) (good i q a) u) ∧ x = center i+u}

theorem feasible_diameter {center : I → ℝ} (hsites : Separated center)
    {good : I → Q → A → Prop} {q : Q} {a : A} {d y x x' : ℝ}
    (hd : 0 ≤ d) (h1 : d < 1)
    (hx : x ∈ feasible center good q a (d^3) y)
    (hx' : x' ∈ feasible center good q a (d^3) y) : |x'-x| ≤ 2*d := by
  obtain ⟨i,u,hu,hy,rfl⟩ := hx
  obtain ⟨j,v,hv,hv',rfl⟩ := hx'
  have hds := cube_le_self hd h1.le
  have hi := near_header hy (resp_unit _ hu)
  have hj := near_header hv' (resp_unit _ hv)
  have hji := unique_header hsites (lt_of_le_of_lt hds h1) hj hi
  subst j
  rw [add_sub_add_left_eq_sub]
  have gap := common_mean_gap hy hv'
  classical
  by_cases hg : good i q a
  · simp only [response, ite_eq_left hg] at gap
    linarith
  · apply cubic_modulus hd
    simpa only [response, ite_eq_right hg] using gap

/-- Optimal worst-case squared radius on the slow side is d². For an
attainable transcript choose the supremum of all feasible targets minus d.
A diameter of at most 2d certifies error at most d uniformly. -/
theorem universal_upper {center : I → ℝ} (hsites : Separated center)
    (good : I → Q → A → Prop) (enc : ℝ → M) (menu : M → Q → A)
    {d : ℝ} (hd : 0 ≤ d) (h1 : d < 1) :
    ∃ dec, RiskBound center good enc menu dec (d^3) (d^2) := by
  let S := fun m q y => feasible center good q (menu m q) (d^3) y
  refine ⟨fun m q y => sSup (S m q y) - d, ?_⟩
  intro i u z hu _ q y hy
  let target := center i + u
  let C := S (enc z) q y
  have hin : target ∈ C := ⟨i,u,hu,hy,rfl⟩
  have hi : ∀ x ∈ C, x ≤ target + 2*d := by
    intro x hx
    have hab := (abs_le.mp (feasible_diameter hsites hd h1 hin hx)).2
    linarith
  have hb : BddAbove C := ⟨target + 2*d,hi⟩
  have hl : target ≤ sSup C := le_csSup hb hin
  have hr : sSup C ≤ target+2*d := csSup_le ⟨target,hin⟩ hi
  have he : |sSup C - d - target| ≤ d := abs_le.mpr ⟨by linarith,by linarith⟩
  have hsq := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hsq
  exact hsq

/-- A common estimate for the two signs has worst squared loss at least t². -/
theorem two_sign_loss (r c t : ℝ) : t^2 ≤ (r-(c+t))^2 ∨ t^2 ≤ (r-(c-t))^2 := by
  by_contra! h
  nlinarith only [h.1,h.2,sq_nonneg (r-c)]

/-- Both signs can give the exact same pair of observations under the SAME
action. The first read has zero perturbation; only the second is moved. -/
theorem sign_transcript {c t s : ℝ} {g : Prop} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hpost : response g t ≤ s) :
    Fits s (pre c t) (pre c t) ∧ Fits s (pre c t) (pre c (-t)) ∧
    Fits s c (post c g t) ∧ Fits s c (post c g (-t)) := by
  classical
  have hodd : response g (-t) = -response g t := by
    by_cases hg : g
    · simp [response, hg]
    · simp [response, hg]
      ring
  have hr : 0 ≤ response g t := by
    by_cases hg : g
    · simpa [response, hg] using ht
    · simpa [response, hg] using pow_nonneg ht 3
  have hsq : pre c (-t) = pre c t := by unfold pre; ring
  simp only [Fits, hsq, sub_self, abs_zero, post, hodd]
  exact ⟨hs,hs,abs_le.mpr ⟨by linarith,by linarith⟩,
    abs_le.mpr ⟨by linarith,by linarith⟩⟩

private theorem shared_lower {center : I → ℝ} {good : I → Q → A → Prop}
    {enc : ℝ → M} {menu : M → Q → A} {dec : M → Q → ℝ → ℝ} {s B t : ℝ}
    (h : RiskBound center good enc menu dec s B) (i : I) (q : Q)
    (ht : 0 ≤ t) (h1 : t ≤ 1) (hs : 0 ≤ s)
    (hread : response (good i q (menu (enc (pre (center i) t)) q)) t ≤ s) : t^2 ≤ B := by
  let c := center i
  let m := enc (pre c t)
  obtain ⟨h1p,h1m,h2p,h2m⟩ := sign_transcript (c:=c) ht hs hread
  have hp := h i t (pre c t) (by simpa only [abs_of_nonneg ht] using h1) h1p q c h2p
  have hm := h i (-t) (pre c t) (by simpa only [abs_neg,abs_of_nonneg ht] using h1) h1m q c h2m
  rcases two_sign_loss (dec m q c) c t with hl | hr
  · exact hl.trans hp
  · apply hr.trans
    simpa only [sub_eq_add_neg] using hm

/-- If the tuple cover fails, at each sheet's common first observation
a bad query may depend on its actual retained message. -/
theorem below_cover_lower {center : I → ℝ} {good : I → Q → A → Prop}
    {enc : ℝ → M} {menu : M → Q → A} {dec : M → Q → ℝ → ℝ} {d B : ℝ}
    (hd : 0 ≤ d) (h1 : d ≤ 1) (hn : ¬ ∀ i, ∃ m, ∀ q, good i q (menu m q))
    (h : RiskBound center good enc menu dec (d^3) B) : d^2 ≤ B := by
  classical
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  obtain ⟨q,hq⟩ := hi (enc (pre (center i) d))
  apply shared_lower h i q hd h1 (pow_nonneg hd 3)
  simp [response,hq]

/-- Universal matching lower bound at radius s on the covered side. -/
theorem universal_lower {center : I → ℝ} {good : I → Q → A → Prop}
    {enc : ℝ → M} {menu : M → Q → A} {dec : M → Q → ℝ → ℝ} {s B : ℝ}
    (i : I) (q : Q) (hs : 0 ≤ s) (h1 : s ≤ 1)
    (h : RiskBound center good enc menu dec s B) : s^2 ≤ B := by
  apply shared_lower h i q hs h1 hs
  classical
  by_cases hg : good i q (menu (enc (pre (center i) s)) q)
  · simp [response,hg]
  · simpa [response,hg] using cube_le_self hs h1

/-- For every accuracy requirement strictly below the cubic collision lower
bound but allowing the linear risk, exactly the same tuple-cover test applies.
In particular this may be applied to an arbitrary fixed constant times s². -/
theorem threshold_band_iff {center : I → ℝ} [Nonempty I] (hsites : Separated center)
    (good : I → Q → A → Prop) {d B : ℝ} (hd : 0 ≤ d) (h1 : d < 1)
    (budget : (d^3)^2 ≤ B) (target : B < d^2) :
    (∃ (enc : ℝ → M) (menu : M → Q → A) (dec : M → Q → ℝ → ℝ),
      RiskBound center good enc menu dec (d^3) B) ↔
    (∃ menu : M → Q → A, ∀ i, ∃ m, ∀ q, good i q (menu m q)) := by
  classical
  constructor
  · rintro ⟨enc,menu,dec,hr⟩
    refine ⟨menu, ?_⟩
    by_contra hn
    exact (not_le_of_gt target) (below_cover_lower hd h1.le hn hr)
  · rintro ⟨menu, hm⟩
    let label := fun i => (hm i).choose
    have hc : ∀ i q, good i q (menu (label i) q) := fun i => (hm i).choose_spec
    obtain ⟨enc,he⟩ := covered_upper hsites label hc
      (lt_of_le_of_lt (cube_le_self hd h1.le) h1)
    exact ⟨enc,menu,fun _ _ y => y,fun i u z hu hz q y hy => (he i u z hu hz q y hy).trans budget⟩

/-- Pointwise threshold at every 0<d<1. The same label chosen from the
first scalar must serve all late queries, including when enc depends on d. -/
theorem fast_at_radius_iff {center : I → ℝ} [Nonempty I] (hsites : Separated center)
    (good : I → Q → A → Prop) {d : ℝ} (hd : 0 < d) (h1 : d < 1) :
    (∃ (enc : ℝ → M) (menu : M → Q → A) (dec : M → Q → ℝ → ℝ),
      RiskBound center good enc menu dec (d^3) ((d^3)^2)) ↔
    (∃ menu : M → Q → A, ∀ i, ∃ m, ∀ q, good i q (menu m q)) := by
  classical
  have hstrict : d^3 < d := by
    have hp := mul_pos (mul_pos hd (sub_pos.mpr h1)) (by linarith : 0 < 1+d)
    nlinarith only [hp]
  apply threshold_band_iff hsites good hd.le h1 le_rfl
  exact pow_lt_pow_left₀ hstrict (pow_nonneg hd.le 3) (by decide)

/-- The exact optimal worst-case squared risk with a fixed message alphabet.
The two bounds quantify over all encoders, message-dependent action tuples
and real decoders, and the upper side supplies a single protocol for all
states, queries, and admissible noise realizations. -/
theorem exact_minimax {center : I → ℝ} [Nonempty I] [Nonempty M] [Nonempty Q]
    [Nonempty A] (hsites : Separated center) (good : I → Q → A → Prop)
    {d : ℝ} (hd : 0 ≤ d) (h1 : d < 1) :
    ∃ optimum : ℝ,
      ((∃ menu : M → Q → A, ∀ i, ∃ m, ∀ q, good i q (menu m q)) →
        optimum = (d^3)^2) ∧
      ((¬ ∃ menu : M → Q → A, ∀ i, ∃ m, ∀ q, good i q (menu m q)) →
        optimum = d^2) ∧
      (∃ (enc : ℝ → M) (menu : M → Q → A) (dec : M → Q → ℝ → ℝ),
        RiskBound center good enc menu dec (d^3) optimum) ∧
      ∀ (enc : ℝ → M) (menu : M → Q → A) (dec : M → Q → ℝ → ℝ) (B : ℝ),
        RiskBound center good enc menu dec (d^3) B → optimum ≤ B := by
  classical
  by_cases hc : ∃ menu : M → Q → A, ∀ i, ∃ m, ∀ q, good i q (menu m q)
  · obtain ⟨menu,hm⟩ := hc
    let label := fun i => (hm i).choose
    have hl : ∀ i q, good i q (menu (label i) q) := fun i => (hm i).choose_spec
    have hs := lt_of_le_of_lt (cube_le_self hd h1.le) h1
    obtain ⟨enc,he⟩ := covered_upper hsites label hl hs
    exact ⟨(d^3)^2,fun _ => rfl,fun hn => (hn ⟨menu,hm⟩).elim,⟨enc,menu,_,he⟩,
      fun _ _ _ _ hr => universal_lower (Classical.arbitrary I) (Classical.arbitrary Q)
        (pow_nonneg hd 3) hs.le hr⟩
  · let enc : ℝ → M := fun _ => Classical.arbitrary M
    let menu : M → Q → A := fun _ _ => Classical.arbitrary A
    obtain ⟨dec,he⟩ := universal_upper hsites good enc menu hd h1
    exact ⟨d^2,fun h => (hc h).elim,fun _ => rfl,⟨enc,menu,dec,he⟩,
      fun _ m _ _ hr => below_cover_lower hd h1.le (fun h => hc ⟨m,h⟩) hr⟩

/-- At zero perturbation even a constant message and constant action suffice. -/
theorem zero_noise_exact {center : I → ℝ} (hsites : Separated center)
    (good : I → Q → A → Prop) (a : A) :
    ∃ dec, RiskBound center good (fun _ => ()) (fun _ _ => a) dec 0 0 := by
  simpa using universal_upper hsites good (fun _ => ()) (fun _ _ => a)
    (d:=0) le_rfl (by norm_num)

/-- Three actual scalar folds. Each of the three actions is cubic on its
own site and linear at the other two. -/
def triangleGood (i : Fin 3) (_ : Unit) (a : Fin 3) := a ≠ i

theorem triangle_one_message :
    ¬ ∃ menu : Unit → Unit → Fin 3, ∀ i, ∃ m, ∀ q, triangleGood i q (menu m q) := by
  rintro ⟨menu,hm⟩
  obtain ⟨m,h⟩ := hm (menu () ())
  cases m
  exact h () rfl

theorem triangle_two_messages :
    ∃ menu : Bool → Unit → Fin 3, ∀ i, ∃ m, ∀ q, triangleGood i q (menu m q) := by
  refine ⟨fun m _ => if m then 1 else 0, ?_⟩
  intro i
  by_cases h : i = 0
  · subst i
    exact ⟨true,fun _ => (by decide : (1:Fin 3) ≠ 0)⟩
  · exact ⟨false,fun _ => Ne.symm h⟩

/-- The scalar minimax benchmark for this example, with attainment. -/
def TriangleOpt (M : Type) (s B : ℝ) : Prop :=
  let center := fun i : Fin 3 => (4:ℝ) * (i.val:ℝ)
  (∃ (enc : ℝ → M) (menu : M → Unit → Fin 3) (dec : M → Unit → ℝ → ℝ),
    RiskBound center triangleGood enc menu dec s B) ∧
    ∀ (enc : ℝ → M) (menu : M → Unit → Fin 3) (dec : M → Unit → ℝ → ℝ) (B' : ℝ),
      RiskBound center triangleGood enc menu dec s B' → B ≤ B'

/-- All pairs share a stable action. No retained bit gives risk d²; one
bit gives (d³)². At d=0 both are exactly zero. -/
theorem triangle_minimax {d : ℝ} (hd : 0 ≤ d) (h1 : d < 1) :
    (∀ i j : Fin 3, ∃ a : Fin 3, a ≠ i ∧ a ≠ j) ∧
    TriangleOpt Unit (d^3) (d^2) ∧ TriangleOpt Bool (d^3) ((d^3)^2) := by
  obtain ⟨b,_,hc,hu,hl⟩ := exact_minimax (M:=Unit) (fin_centers_separated 3) triangleGood hd h1
  obtain ⟨b',hc',_,hu',hl'⟩ := exact_minimax (M:=Bool) (fin_centers_separated 3) triangleGood hd h1
  rw [hc triangle_one_message] at hu hl
  rw [hc' triangle_two_messages] at hu' hl'
  refine ⟨?_, ⟨hu,hl⟩, ⟨hu',hl'⟩⟩
  intro i j
  by_cases hz : (0:Fin 3) ≠ i ∧ (0:Fin 3) ≠ j
  · exact ⟨0,hz⟩
  by_cases ho : (1:Fin 3) ≠ i ∧ (1:Fin 3) ≠ j
  · exact ⟨1,ho⟩
  exact ⟨2,by omega⟩

end M5Cubic

#print axioms M5Cubic.nat_centers_separated
#print axioms M5Cubic.fin_centers_separated
#print axioms M5Cubic.cubic_one_sided
#print axioms M5Cubic.cubic_modulus
#print axioms M5Cubic.common_mean_gap
#print axioms M5Cubic.unit_pow
#print axioms M5Cubic.cube_le_self
#print axioms M5Cubic.resp_unit
#print axioms M5Cubic.near_header
#print axioms M5Cubic.unique_header
#print axioms M5Cubic.first_sheet
#print axioms M5Cubic.covered_upper
#print axioms M5Cubic.feasible_diameter
#print axioms M5Cubic.universal_upper
#print axioms M5Cubic.two_sign_loss
#print axioms M5Cubic.sign_transcript
#print axioms M5Cubic.shared_lower
#print axioms M5Cubic.below_cover_lower
#print axioms M5Cubic.universal_lower
#print axioms M5Cubic.threshold_band_iff
#print axioms M5Cubic.fast_at_radius_iff
#print axioms M5Cubic.exact_minimax
#print axioms M5Cubic.zero_noise_exact
#print axioms M5Cubic.triangle_one_message
#print axioms M5Cubic.triangle_two_messages
#print axioms M5Cubic.triangle_minimax
