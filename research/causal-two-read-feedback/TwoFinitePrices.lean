import TwoAttainment

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section RationalWeights

variable {S : Type} [Fintype S]

def countWeights (k : ℕ) (w : S → ℝ) (i : S) := ⌈(2:ℝ)^k*w i⌉₊

def meterCount (k : ℕ) (w : S → ℝ) := ∑ i,countWeights k w i

def rationalLaw (N : ℕ) (w : S → ℝ) :=
  ∃ n : ℕ,0<n ∧ n≤N ∧ ∀ i,∃ m : ℕ,m≤n ∧ w i=(m:ℝ)/(n:ℝ)

def moreMass (r k : ℕ) := 1+(r:ℝ)*pix k

theorem more_positive (r k : ℕ) : 0<moreMass r k := by
  have he := pix_pos k
  unfold moreMass
  positivity

theorem cap_support (w : S → ℝ) :
    (∑ i,if 0<w i then (1:ℝ) else 0)=liveCount w := by
  rw [liveCount,Fintype.card_subtype]
  simp

theorem meterCount_bounds (k : ℕ) {w : S → ℝ} (hw : distribution w) :
    2^k≤meterCount k w ∧ meterCount k w≤2^k+liveCount w := by
  have he : (∑ i,(2:ℝ)^k*w i)=2^k := by rw [←Finset.mul_sum,hw.2,mul_one]
  have ht (i : S) :
      (countWeights k w i:ℝ)≤(2:ℝ)^k*w i+(if 0<w i then 1 else 0) := by
    by_cases hi : 0<w i
    · rw [ite_eq_left hi]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    have hz := le_antisymm (not_lt.mp hi) (hw.1 i)
    simp [countWeights,hz]
  have hl : (2:ℝ)^k≤(meterCount k w:ℝ) := by
    rw [meterCount,Nat.cast_sum,←he]
    exact Finset.sum_le_sum fun i _ => Nat.le_ceil _
  have hu : (meterCount k w:ℝ)≤(2:ℝ)^k+liveCount w := by
    rw [meterCount,Nat.cast_sum,←he,←cap_support,←Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => ht i
  exact_mod_cast And.intro hl hu

theorem mass_exists (k : ℕ) {w : S → ℝ} (hw : distribution w) {r : ℕ} (hr : liveCount w≤r) :
    ∃ v : S → ℝ,distribution v ∧ rationalLaw (2^k+r) v ∧
      liveCount v≤liveCount w ∧ ∀ i,w i≤moreMass r k*v i := by
  obtain ⟨ha,hb⟩ := meterCount_bounds k hw
  have he := hb.trans (Nat.add_le_add_left hr _)
  let N := meterCount k w
  have hn : 0<N := lt_of_lt_of_le (by positivity) ha
  have hu : 0<(N:ℝ) := by exact_mod_cast hn
  let v (i : S) := (countWeights k w i:ℝ)/(N:ℝ)
  refine ⟨v,⟨fun _ => by unfold v;positivity,?_⟩,⟨N,hn,he,fun i =>
    ⟨_,Finset.single_le_sum (f:=countWeights k w) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i),rfl⟩⟩,?_,fun i => ?_⟩
  · simp only [v,←Finset.sum_div,←Nat.cast_sum]
    exact div_self hu.ne'
  · have hh (i : S) (hi : 0<v i) : 0<w i := by
      by_contra! hx
      have hz := le_antisymm hx (hw.1 i)
      simp [v,countWeights,hz] at hi
    exact Fintype.card_le_of_injective
      (fun i : {j // 0<v j} => (⟨i.val,hh i.val i.property⟩ : {j // 0<w j}))
      (fun _ _ eq => Subtype.ext (congrArg (fun i : {j // 0<w j} => i.val) eq))
  have hh : (N:ℝ)≤(2:ℝ)^k+r := by exact_mod_cast he
  have hm : (N:ℝ)≤moreMass r k*(2:ℝ)^k := by
    rw [moreMass,add_mul,one_mul,mul_assoc,mul_comm (pix k),pix_mul,mul_one]
    exact hh
  unfold v
  rw [←mul_div_assoc,le_div_iff₀ hu]
  calc
    _ ≤ (moreMass r k*(2:ℝ)^k)*w i := (mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_right hm (hw.1 i))
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (more_positive _ _).le

end RationalWeights

section Dominance

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

theorem lift_energy (F : Fog J H) : ‖flatLift (fogMean F)‖^2=baseW F := by
  rw [flatLift,lift_sq,norm_smul,Real.norm_eq_abs,baseW]
  norm_num
  ring

theorem cone_minimum {D : Wiring M K L} {X : Yard J K L} (hx : cones D X)
    (F : Fog J H) (j : K) :
    0≤baseW F+capAvg D (fun l => X.2 l^2) j-2*⟪flatLift (fogMean F),X.1 j⟫_ℝ := by
  have he := sq_nonneg ‖flatLift (fogMean F)-X.1 j‖
  rw [norm_sub_sq_real,lift_energy] at he
  have hh := (sq_le_sq₀ (norm_nonneg _)
    ((norm_nonneg _).trans (hx.1 j))).mpr (hx.1 j)
  have hg := sq_mean (fun y => X.2 (D.last j y))
  unfold capAvg at hh ⊢
  unfold radialMean at hg
  linarith only [he,hg,hh,show 0≤radialSpread (fun y => X.2 (D.last j y)) from sq_nonneg _]

theorem public_nonnegative {D : Wiring M K L} {X : Yard J K L} (hx : cones D X)
    (F : Fog J H) (m : M) : 0≤fogCone D X F m := by
  rw [fog_cone_formula]
  have he := le_fair fun r => cone_minimum hx F (D.pick m r)
  rw [fair] at he ⊢
  unfold baseW flatLift at he
  linarith only [he]

theorem short_nonnegative {j : M → K} {X : Yard J K Unit} (hx : cones (oneWire j) X)
    (F : Fog J H) (m : M) : 0≤halfFee F (X.2 ()) (X.1 (j m)) := by
  rw [one_cost _ j X]
  linarith only [public_nonnegative hx F m,(base_range F).1]

variable {S : Type} [Fintype S]

theorem weight_le {v w : S → ℝ} {q : ℝ} (h : ∀ i,w i≤q*v i)
    (g : S → ℝ) (hg : ∀ i,0≤g i) :
    (∑ i,w i*g i)≤q*∑ i,v i*g i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    (mul_le_mul_of_nonneg_right (h i) (hg i)).trans_eq (mul_assoc _ _ _)

variable [Fintype K] [Fintype L]
variable {v w : S → ℝ} {q : ℝ}

theorem dominate_prices (D : Wiring M K L) (u : S → M) (F : S → Fog J H)
    (hw : distribution w) (hv : distribution v) (h : ∀ i,w i≤q*v i) :
    fogValue D u F w≤q*fogValue D u F v := by
  obtain ⟨X,hx,he⟩ := fog_value_exact D u F v hv
  rw [←he]
  exact (fog_value_floor D u F w hw hx.1).trans
    (weight_le h _ (fun i => public_nonnegative hx.1 _ _))

theorem dominate_short (j : M → K) (u : S → M) (F : S → Fog J H)
    (hw : distribution w) (hv : distribution v) (h : ∀ i,w i≤q*v i) :
    halfValue j u F w≤q*halfValue j u F v := by
  obtain ⟨X,hx,he⟩ := half_attained j u F v hv
  rw [←he]
  exact (half_floor j u F w hw hx.1).trans
    (weight_le h _ (fun i => short_nonnegative hx.1 (F i) (u i)))

end Dominance

section Mesh

theorem finitely_rational (S : Type) [Fintype S] (N : ℕ) :
    Set.Finite {w : S → ℝ | rationalLaw N w} := by
  classical
  let q (p : Fin (N+1) × (S → Fin (N+1))) (i : S) :=
    ((p.2 i).val:ℝ)/(p.1.val:ℝ)
  refine (Set.finite_range q).subset ?_
  rintro w ⟨n,_,hn,h⟩
  choose m hm he using h
  exact ⟨(⟨n,Nat.lt_succ_of_le hn⟩,fun i => ⟨m i,Nat.lt_succ_of_le ((hm i).trans hn)⟩),funext fun i => (he i).symm⟩

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {A : Type} [Fintype K] [Fintype L]

def meshPrices (D : Wiring M K L) (u : A → M) (F : A → Fog J H) (k : ℕ) (E : ℝ) :=
  ∀ (s : Finset A) (w : (↥s) → ℝ),distribution w →
    liveCount w≤priceRank D (fun i : ↥s => u i.val) (fun i => F i.val) →
    liveCount w≤supportLimit J K → rationalLaw (2^k+supportLimit J K) w →
    fogValue D (fun i => u i.val) (fun i => F i.val) w≤E

def meshHalf (j : M → K) (u : A → M) (F : A → Fog J H) (k : ℕ) (E : ℝ) :=
  ∀ (s : Finset A) (w : (↥s) → ℝ),distribution w →
    liveCount w≤priceRank (oneWire j) (fun i : ↥s => u i.val) (fun i => F i.val) →
    liveCount w≤supportLimit J K → rationalLaw (2^k+supportLimit J K) w →
    halfValue j (fun i => u i.val) (fun i => F i.val) w≤E

variable {D : Wiring M K L} {u : A → M} {F : A → Fog J H} {E : ℝ} {k : ℕ}

theorem mesh_required (k : ℕ) (h : fogPrices D u F E) : meshPrices D u F k E :=
  fun s w hw _ _ _ => h s w hw

theorem mesh_upper (j : K) (hd : ∀ i,keyed D (u i)) (h : meshPrices D u F k E) :
    fogPrices D u F (moreMass (supportLimit J K) k*E) := by
  by_contra hn
  obtain ⟨s,w,hw,hr,hl,he⟩ := (price_obstruction j D u F _ hd).mp hn
  obtain ⟨v,hv,hq,hs,hh⟩ := mass_exists k hw hl
  have hp := h s v hv (hs.trans hr) (hs.trans hl) hq
  exact (not_le.mpr he) ((dominate_prices _ _ _ hw hv hh).trans
    (mul_le_mul_of_nonneg_left hp (more_positive _ _).le))

theorem mesh_half_required {j : M → K} (k : ℕ) (h : halfPrices j u F E) :
    meshHalf j u F k E := fun s w hw _ _ _ => h s w hw

theorem mesh_half_upper {j : M → K} (a : K) (hd : ∀ i,j (u i)≠a)
    (h : meshHalf j u F k E) :
    halfPrices j u F (moreMass (supportLimit J K) k*E) := by
  by_contra hn
  obtain ⟨s,w,hw,hr,hl,he⟩ := (half_obstruction a j u F _ hd).mp hn
  obtain ⟨v,hv,hq,hs,hh⟩ := mass_exists k hw hl
  have hp := h s v hv (hs.trans hr) (hs.trans hl) hq
  exact (not_le.mpr he) ((dominate_short _ _ _ hw hv hh).trans
    (mul_le_mul_of_nonneg_left hp (more_positive _ _).le))

end Mesh

section Audited

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

def auditedCut (online : Bool) (W : List I → Fog J H) (M K L : Type)
    [Fintype K] [Fintype L] (N k : ℕ) (E : ℝ) :=
  if Fintype.card L=1 then ∀ w : CutWord I N,64+baseW (W w.val)≤E
  else if Fintype.card K=1 then ∀ w : CutWord I N,48+baseW (W w.val)≤E
  else if Fintype.card L=2 then ∀ w : CutWord I N,baseW (W w.val)≤E
  else if Fintype.card L=3 then
    ∃ (f : CutWord I N → M) (j : M → K) (a : K),consistentCut online f ∧
      (∀ u,j (f u)≠a) ∧ meshHalf j f (fun w => W w.val) k E
  else
    ∃ (f : CutWord I N → M) (D : Wiring M K L),consistentCut online f ∧
      (∀ u,keyed D (f u)) ∧ meshPrices D f (fun w => W w.val) k E

variable [Fintype M] [Fintype K] [Fintype L]
variable {online : Bool} {W : List I → Fog J H} {E : ℝ} {k n : ℕ}

theorem audited_required (k : ℕ) (h : fogWindow online W M K L (horizon online M n) E) :
    auditedCut online W M K L (horizon online M n) k E := by
  have hh := h
  obtain ⟨f,T,_,ht⟩ := hh
  have hk : 0<Fintype.card K := Fintype.card_pos_iff.mpr ⟨T.hand (f []) true⟩
  have hl : 0<Fintype.card L := Fintype.card_pos_iff.mpr ⟨T.save (T.hand (f []) true) true⟩
  unfold auditedCut
  split
  next he =>
    let _ := card_one_type L he
    exact fun w => (keep_none_lower _ T _).trans (ht w.val w.property)
  split
  next he =>
    let _ := card_one_type K he
    exact fun w => (keep_y_lower _ T _).trans (ht w.val w.property)
  split
  next he =>
    exact fun w => (keep_u_lower he.le _ T _).trans (ht w.val w.property)
  split
  next he =>
    obtain ⟨g,j,a,hg,hj,hp⟩ :=
      (window_three_prices online W M (K:=K) (by omega) he n E).mp h
    exact ⟨g,j,a,hg,hj,mesh_half_required k hp⟩
  obtain ⟨g,D,hg,hd,hp⟩ :=
    (window_prices online W M (K:=K) (L:=L) (by omega) (by omega) _ E).mp h
  exact ⟨g,D,hg,hd,mesh_required k hp⟩

variable [Nonempty M] [Nonempty K] [Nonempty L]

omit [Fintype K] [Fintype L] [Nonempty K] [Nonempty L] in
theorem sample_scalar (q : Fog J H → ℝ)
    (hb : ∀ G : List I → Fog J H,(∀ w,q (G w)≤E) → fogFits online G M K L E)
    (h : ∀ u : CutWord I (horizon online M n),q (W u.val)≤E) :
    fogWindow online W M K L (horizon online M n) E := by
  obtain ⟨p,hp,_⟩ := writer_project (one_name I M online Classical.ofNonempty) n
  exact sample_project.mpr ⟨p,hp,hb _ (fun w => h ⟨p w,(hp w).1⟩)⟩

theorem audited_sufficient (he : 0≤E)
    (h : auditedCut online W M K L (horizon online M n) k E) :
    fogWindow online W M K L (horizon online M n) (moreMass (supportLimit J K) k*E) := by
  have hk : 0<Fintype.card K := Fintype.card_pos
  have hl : 0<Fintype.card L := Fintype.card_pos
  have hm : E≤moreMass (supportLimit J K) k*E := by
    apply le_mul_of_one_le_left he
    have hp := pix_pos k
    exact le_add_of_nonneg_right (by positivity)
  unfold auditedCut at h
  split at h
  next h₁ =>
    refine raise_window (sample_scalar (fun F => 64+baseW F) ?_ h) hm
    exact fun G => (public_one_last online G h₁ E).mpr
  split at h
  next h₁ =>
    refine raise_window (sample_scalar (fun F => 48+baseW F) ?_ h) hm
    exact fun G => (public_one_middle online G h₁ (by omega) E).mpr
  split at h
  next h₁ =>
    refine raise_window (sample_scalar baseW ?_ h) hm
    exact fun G => (public_two_last online G (by omega) h₁ E).mpr
  split at h
  next h₁ =>
    obtain ⟨f,j,a,hf,hj,hp⟩ := h
    exact short_priced_upper h₁.ge ⟨f,j,a,hf,hj,mesh_half_upper _ hj hp⟩
  obtain ⟨f,D,hf,hd,hp⟩ := h
  apply (window_prices online W M (by omega) (by omega) _ _).mpr
  exact ⟨f,D,hf,hd,mesh_upper Classical.ofNonempty hd hp⟩

end Audited

section AuditLaw

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable [Fintype I] [Fintype M] [Fintype K] [Fintype L]
variable [Nonempty M] [Nonempty K] [Nonempty L]
variable {online : Bool} {W : List I → Fog J H} {E δ : ℝ} {k n : ℕ}

theorem audit_bounds (he : 0≤E) (hd : 0≤δ) (hw : fades W n δ) (k : ℕ) :
    (optimalExtra online W M K L≤E →
      auditedCut online W M K L (horizon online M n) k E) ∧
    (auditedCut online W M K L (horizon online M n) k E →
      optimalExtra online W M K L≤moreMass (supportLimit J K) k*E+48*δ) :=
  ⟨fun h => audited_required k (sampled_necessary (best_budget.mpr h) _),
    fun h => floor_value (sampled_sufficient hd hw (audited_sufficient he h))⟩

theorem enough_rounds (r : ℕ) {ε : ℝ} (hp : 0<ε) (he : 0≤E) (n : ℕ) :
    ∃ k,n≤k ∧ moreMass r k*E≤E+ε := by
  obtain ⟨k,hk⟩ := pick_depth (div_pos hp (show 0<(r:ℝ)*E+1 by positivity))
  have ha := (lt_div_iff₀ (by positivity : 0<(r:ℝ)*E+1)).mp hk
  refine ⟨max n k,le_max_left _ _,?_⟩
  unfold moreMass
  have hc := mul_le_mul_of_nonneg_right (pix_le (le_max_right n k))
    (show 0≤(r:ℝ)*E by positivity)
  linarith only [ha,hc,pix_pos k]

theorem all_audits (he : 0≤E) :
    optimalExtra online W M K L≤E ↔
    ∀ n,auditedCut online W M K L (horizon online M n) n E := by
  rw [←best_budget]
  refine ⟨fun h n => audited_required n (sampled_necessary h _),?_⟩
  intro h
  apply (window_complete _ _ _ _ _ _).mpr
  intro n
  obtain ⟨k,hk,hp⟩ := enough_rounds (supportLimit J K) (pix_pos n) he n
  obtain ⟨f,T,hf,ht⟩ := raise_window (audited_sufficient he (h k)) hp
  exact ⟨f,T,hf,fun w hw => ht w (hw.trans (Nat.add_le_add_right hk _))⟩

theorem audit_refutation (he : 0≤E) :
    E<optimalExtra online W M K L ↔
      ∃ n,¬auditedCut online W M K L (horizon online M n) n E := by
  rw [←not_le,all_audits he,not_forall]

end AuditLaw

end Feedback

#print axioms Feedback.more_positive
#print axioms Feedback.cap_support
#print axioms Feedback.meterCount_bounds
#print axioms Feedback.mass_exists
#print axioms Feedback.lift_energy
#print axioms Feedback.cone_minimum
#print axioms Feedback.public_nonnegative
#print axioms Feedback.short_nonnegative
#print axioms Feedback.weight_le
#print axioms Feedback.dominate_prices
#print axioms Feedback.dominate_short
#print axioms Feedback.finitely_rational
#print axioms Feedback.mesh_required
#print axioms Feedback.mesh_upper
#print axioms Feedback.mesh_half_required
#print axioms Feedback.mesh_half_upper
#print axioms Feedback.audited_required
#print axioms Feedback.sample_scalar
#print axioms Feedback.audited_sufficient
#print axioms Feedback.audit_bounds
#print axioms Feedback.enough_rounds
#print axioms Feedback.all_audits
#print axioms Feedback.audit_refutation
