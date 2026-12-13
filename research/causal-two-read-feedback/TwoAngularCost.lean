import TwoScalarRates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section OneArc

variable {I M K L : Type}
variable {D E x y u : ℝ} {θ : List I → ℝ} {online : Bool}
  {f p : ℝ → ℝ} {b : I → Bool} {G : Finset ℝ}

def shortPoint (x : ℝ) : Facing Bool where
  v := WithLp.toLp 2 fun i => if i then sin x else cos x
  norm := by
    rw [←sq_eq_sq₀ (norm_nonneg _) zero_le_one,EuclideanSpace.real_norm_sq_eq,
      Fintype.sum_bool]
    simpa only [WithLp.ofLp_toLp,ite_true,Bool.false_eq_true,ite_false,one_pow] using
      Real.sin_sq_add_cos_sq x

def arcValue (x : ℝ) := 9*sin (x/2)^2

theorem short_inner (x y : ℝ) : ⟪(shortPoint x).v,(shortPoint y).v⟫_ℝ=cos (x-y) := by
  simp only [plane_product,shortPoint,Fintype.sum_bool,ite_true,
    Bool.false_eq_true,ite_false,cos_sub]
  ring

theorem angle_distance (x y : ℝ) :
    ‖(shortPoint x).v-(shortPoint y).v‖^2=4*sin (|x-y|/2)^2 := by
  have he := Real.cos_two_mul (|x-y|/2)
  rw [mul_div_cancel₀ _ (by norm_num),Real.cos_abs] at he
  rw [norm_sub_sq_real,Facing.norm,Facing.norm,short_inner]
  linarith only [he,Real.sin_sq_add_cos_sq (|x-y|/2)]

theorem unit_delta (hx : unitPt x) (hy : unitPt y) : unitPt |x-y| :=
  ⟨abs_nonneg _,abs_le.mpr (by constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2])⟩

theorem sin_half (hx : unitPt x) : 0≤sin (x/2) :=
  sin_nonneg_of_nonneg_of_le_pi (by linarith only [hx.1]) (by linarith only [hx.2,two_le_pi])

theorem arc_increases (hx : unitPt x) (hy : unitPt y) (h : x<y) :
    arcValue x<arcValue y := by
  have hh := sin_lt_sin_of_lt_of_le_pi_div_two
    (by linarith only [two_le_pi,hx.1] : -(π/2)≤x/2)
    (by linarith only [two_le_pi,hy.2] : y/2≤π/2) (by linarith only [h])
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hh (sin_half hx) (by decide : 2≠0))
    (by norm_num)

theorem arc_le_iff (hx : unitPt x) (hy : unitPt y) : arcValue x≤arcValue y ↔ x≤y := by
  refine ⟨fun h => le_of_not_gt (fun he => h.not_gt (arc_increases hy hx he)),fun h => ?_⟩
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  exact (arc_increases hx hy h).le

end OneArc

section ArcYard

variable {I M K L : Type}
variable {D E x y u : ℝ} {θ : List I → ℝ} {online : Bool}
  {f p : ℝ → ℝ} {b : I → Bool} {G : Finset ℝ}

theorem arc_two (hx : unitPt x) (hy : unitPt y) (hd : unitPt D) (T : VectorTest Bool)
    (ht : bladeCost (shortPoint x) T≤arcValue D)
    (hu : bladeCost (shortPoint y) T≤arcValue D) :
    |x-y|≤D := by
  have hh : halfWidthBill (2*sin (D/2))=arcValue D := by
    rw [halfWidthBill,mul_div_cancel_left₀ _ (by norm_num),arcValue]
  have hv := paired_separation (clearFog (shortPoint x)) (clearFog (shortPoint y)) T
    (show 0≤2*sin (D/2) from mul_nonneg (by norm_num) (sin_half hd))
    (le_trans (le_of_eq (clear_cost_eq (shortPoint x) T)) (ht.trans_eq hh.symm))
    (le_trans (le_of_eq (clear_cost_eq (shortPoint y) T)) (hu.trans_eq hh.symm))
  rw [clear_mean_eq,clear_mean_eq] at hv
  have hw := pow_le_pow_left₀ (norm_nonneg _) hv 2
  rw [angle_distance] at hw
  apply (arc_le_iff (unit_delta hx hy) hd).mp
  unfold arcValue
  linarith only [hw]

theorem arc_ball (hd : unitPt D) (h : |x-y|≤D/2) :
    9*‖(shortPoint x).v-cos (D/2) • (shortPoint y).v‖^2≤arcValue D := by
  have hh := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (by linarith only [hd.2,two_le_pi] : D/2≤π) h
  rw [Real.cos_abs] at hh
  have hp := Real.cos_nonneg_of_mem_Icc
    (show D/2∈Set.Icc (-(π/2)) (π/2) from
      ⟨by linarith only [hd.1,two_le_pi],by linarith only [hd.2,two_le_pi]⟩)
  rw [norm_sub_sq_real,Facing.norm,real_inner_smul_right,short_inner,norm_smul,
    Real.norm_eq_abs,Facing.norm,mul_one,sq_abs,arcValue]
  linarith only [mul_le_mul_of_nonneg_left hh hp,sin_sq_add_cos_sq (D/2)]

def arcCenters (online : Bool) (θ : List I → ℝ) (M : Type) (D : ℝ) :=
  ∃ (z : List I → M) (c : M → ℝ),writes online z ∧ ∀ w,|θ w-c (z w)|≤D/2

theorem exists_axis_radius {S : Set ℝ}
    (h : ∀ x∈S,∀ y∈S,|x-y|≤D) : ∃ c,∀ x∈S,|x-c|≤D/2 := by
  by_cases hs : S.Nonempty
  · obtain ⟨a,ha⟩ := hs
    have hb (x : ℝ) (hx : x∈S) : ∀ y∈S,y≤x+D :=
      fun y hy => by linarith only [(abs_le.mp (h x hx y hy)).1]
    refine ⟨sSup S-D/2,fun x hx => abs_le.mpr ?_⟩
    have hu := csSup_le ⟨x,hx⟩ (hb x hx)
    have hv := le_csSup (show BddAbove S from ⟨a+D,hb a ha⟩) hx
    constructor <;> linarith only [hu,hv]
  exact ⟨0,fun x hx => (hs ⟨x,hx⟩).elim⟩

end ArcYard

section ArcExact

variable {I M K L : Type}
variable {D E x y u : ℝ} {θ : List I → ℝ} {online : Bool}
  {f p : ℝ → ℝ} {b : I → Bool} {G : Finset ℝ}

theorem arc_compress (hd : unitPt D) (ht : ∀ w,unitPt (θ w))
    (h : bladeFits online (shortPoint ∘ θ) M K L (arcValue D)) :
    arcCenters online θ M D := by
  obtain ⟨z,T,hz,hu⟩ := h
  let S (m : M) := {t | ∃ w,z w=m ∧ θ w=t}
  have hh (m : M) : ∀ x∈S m,∀ y∈S m,|x-y|≤D := by
    rintro _ ⟨u,hx,rfl⟩ _ ⟨v,hy,rfl⟩
    apply arc_two (ht u) (ht v) hd (vectorRow T m)
    · rw [←hx]
      exact hu u
    rw [←hy]
    exact hu v
  choose c hc using fun m => exists_axis_radius (hh m)
  exact ⟨z,c,hz,fun w => hc _ _ ⟨w,rfl,rfl⟩⟩

theorem arc_supply (hd : unitPt D) (h : arcCenters online θ M D) :
    bladeFits online (shortPoint ∘ θ) M (M × Bool) SignPair (arcValue D) := by
  obtain ⟨z,c,hz,hc⟩ := h
  exact ball_suffices ⟨z,fun m => cos (D/2) • (shortPoint (c m)).v,hz,fun w => arc_ball hd (hc w)⟩

theorem arc_stage [Fintype M] [Fintype K] [Fintype L] (hd : unitPt D)
    (ht : ∀ w,unitPt (θ w))
    (hk : 2*Fintype.card M≤Fintype.card K) (hl : 4≤Fintype.card L) :
    bladeFits online (shortPoint ∘ θ) M K L (arcValue D) ↔ arcCenters online θ M D := by
  refine ⟨arc_compress hd ht,fun h => ?_⟩
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (M × Bool)≤Fintype.card K by
      rw [Fintype.card_prod,Fintype.card_bool];omega)
  have hn : Nonempty M := by obtain ⟨z,_⟩ := h;exact ⟨z []⟩
  rw [←seen_budgets]
  exact fog_extend (Function.Embedding.refl M) i (Classical.choice (four_embed hl))
    ((seen_budgets _ _ _ _ _ _).mpr (arc_supply hd h))

def dial (f : ℝ → ℝ) := StrictMonoOn f (Set.Icc 0 1) ∧
  ContinuousOn f (Set.Icc 0 1) ∧ f 0=0 ∧ f 1=1

theorem dial_unit (h : dial f) (hx : unitPt x) : unitPt (f x) :=
  ⟨h.2.2.1.symm.trans_le (h.1.monotoneOn atZero hx hx.1),
    (h.1.monotoneOn hx atOne hx.2).trans_eq h.2.2.2⟩

def readAngle (f : ℝ → ℝ) (b : I → Bool) (w : List I) := f (axisAt b w).val

def arcWorld (f : ℝ → ℝ) (b : I → Bool) := shortPoint ∘ readAngle f b

theorem dial_exact [Fintype M] [Fintype K] [Fintype L] (hd : unitPt D) (hf : dial f)
    (hk : 2*Fintype.card M≤Fintype.card K) (hl : 4≤Fintype.card L) :
    bladeFits online (arcWorld f b) M K L (arcValue D) ↔
      arcCenters online (readAngle f b) M D :=
  arc_stage hd (fun w => dial_unit hf (axisAt b w).property) hk hl

end ArcExact

section ArcMesh

variable {I M K L : Type}
variable {D E x y u : ℝ} {θ : List I → ℝ} {online : Bool}
  {f p : ℝ → ℝ} {b : I → Bool} {G : Finset ℝ}

def angleRow (f : ℝ → ℝ) (D c : ℝ) := {x | x∈Set.Icc (0:ℝ) 1 ∧ |f x-c|≤D/2}

theorem angle_convex (hf : dial f) (c : ℝ) : isIntervalTest (angleRow f D c) := by
  constructor
  · exact isClosed_Icc.isClosed_le ((hf.2.1.sub continuousOn_const).abs) continuousOn_const
  rintro x y z ⟨hx,hx'⟩ ⟨hy,hy'⟩ hz
  have hu : z∈Set.Icc (0:ℝ) 1 := ⟨hx.1.trans hz.1,hz.2.trans hy.2⟩
  refine ⟨hu,abs_le.mpr ⟨?_,?_⟩⟩
  · exact (abs_le.mp hx').1.trans (sub_le_sub_right (hf.1.monotoneOn hx hu hz.1) c)
  exact (sub_le_sub_right (hf.1.monotoneOn hu hy hz.2) c).trans (abs_le.mp hy').2

theorem arc_mesh [Fintype M] (hf : dial f) (hb : Function.Surjective b)
    (hd : unitPt D) (ht : bladeFits online (arcWorld f b) M K L (arcValue D)) :
    ∃ (G : Finset ℝ) (hg : CutsIn G),routeDomain online G (Fintype.card M) ∧
      metricMesh f hg D := by
  obtain ⟨z,c,hz,hc⟩ := arc_compress hd
    (fun w => dial_unit hf (axisAt b w).property) ht
  obtain ⟨G,hg,hu,hv⟩ := axis_partition hb
    (fun m => angle_convex (D:=D) hf (c m)) hz (fun w => ⟨(axisAt b w).property,hc w⟩)
  refine ⟨G,hg,hu,fun j => ?_⟩
  obtain ⟨m,ha,hb'⟩ := hv j
  linarith only [(abs_le.mp ha.2).1,(abs_le.mp hb'.2).2]

theorem lift_centers {A : Type} [Nonempty A] (i : A ↪ M) (h : arcCenters online θ A D) :
    arcCenters online θ M D := by
  obtain ⟨z,c,hz,hc⟩ := h
  refine ⟨_,fun m => c (Function.invFun i m),pass_writes i hz,fun w => ?_⟩
  dsimp only
  rw [Function.leftInverse_invFun i.injective (z w)]
  exact hc w

theorem arc_span [Fintype M] (hf : dial f) {hg : CutsIn G}
    (hd : routeDomain online G (Fintype.card M)) (hc : metricMesh f hg D)
    (b : I → Bool) : arcCenters online (readAngle f b) M D := by
  let _ : Nonempty (Cell G) := ⟨axisName b G []⟩
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Cell G)≤Fintype.card M from (cell_count hg).trans_le hd.1)
  let c := fun j : Cell G => (f j.val+f (boundary hg j))/2
  have hh (j : Cell G) : j.val∈angleRow f D (c j) ∧ boundary hg j∈angleRow f D (c j) := by
    have hx := listed_unit hg (listed_left j)
    have hy := listed_unit hg (listed_right hg j)
    have hp := hf.1 hx hy (boundary_mem hg j).2
    refine ⟨⟨hx,abs_le.mpr ?_⟩,⟨hy,abs_le.mpr ?_⟩⟩ <;>
      unfold c <;> constructor <;> linarith only [hc j,hp]
  exact lift_centers i ⟨_,c,axis_writes b hg hd.2,
    fun w => (axis_accept hg (fun j => angle_convex hf (c j)) hh b w).2⟩

end ArcMesh

section ArcFloor

variable {I M K L : Type}
variable {D E x y u : ℝ} {θ : List I → ℝ} {online : Bool}
  {f p : ℝ → ℝ} {b : I → Bool} {G : Finset ℝ}

theorem arc_online_iff [Fintype M] [Fintype K] [Fintype L] (hf : dial f)
    (hb : Function.Surjective b) (hk : 2*Fintype.card M≤Fintype.card K)
    (hl : 4≤Fintype.card L) (hp : unitPt D) :
    bladeFits true (arcWorld f b) M K L (arcValue D) ↔
      ∃ G∈(wallGrid (Fintype.card M)).powerset,∃ hg : CutsIn G,
        routeDomain true G (Fintype.card M) ∧ metricMesh f hg D := by
  constructor
  · intro ht
    obtain ⟨G,hg,hd,hc⟩ := arc_mesh hf hb hp ht
    exact ⟨G,Finset.mem_powerset.mpr (wall_grid hg hd),hg,hd,hc⟩
  rintro ⟨G,_,hg,hd,hc⟩
  exact (dial_exact hp hf hk hl).mpr (arc_span hf hd hc b)

theorem arc_reverse [Fintype M] (hf : dial f) (hb : Function.Surjective b)
    (h : bladeFits online (arcWorld f b) M K L E)
    (hu : unitPt u) (he : E≤arcValue u) :
    ∃ (D : ℝ) (G : Finset ℝ) (hg : CutsIn G),unitPt D ∧ arcValue D=E ∧
      routeDomain online G (Fintype.card M) ∧ metricMesh f hg D := by
  have hp := floor_sample (sampled_necessary ((seen_budgets _ _ _ _ _ _).mpr h) 0)
  have ha : Continuous arcValue := by unfold arcValue; fun_prop
  have hv : arcValue 0≤E := by norm_num [arcValue];exact hp
  obtain ⟨D,hd,hD⟩ := intermediate_value_Icc hu.1 ha.continuousOn (Set.mem_Icc.mpr ⟨hv,he⟩)
  have ht : unitPt D := ⟨hd.1,hd.2.trans hu.2⟩
  obtain ⟨G,hg,hd',hc⟩ := arc_mesh hf hb ht (M:=M) (K:=K) (L:=L)
    (online:=online) (by rwa [hD])
  exact ⟨D,G,hg,ht,hD,hd',hc⟩

theorem arc_toll [Fintype M] (hf : dial f) (hb : Function.Surjective b)
    (h : bladeFits online (arcWorld f b) M K L E) (hu : unitPt u)
    (hl : ∀ D G (hg : CutsIn G),unitPt D → routeDomain online G (Fintype.card M) →
      metricMesh f hg D → u≤D) : arcValue u≤E := by
  by_contra! hh
  obtain ⟨D,G,hg,ht,hD,hd,hc⟩ := arc_reverse hf hb h hu hh.le
  exact hh.not_ge (((arc_le_iff hu ht).mpr (hl D G hg ht hd hc)).trans_eq hD)

theorem one_step {m : ℕ} (hm : 0<m) : unitPt (1/m) := by
  have hv : (1:ℝ)≤m := by exact_mod_cast hm
  exact ⟨by positivity,(div_le_one (by linarith only [hv])).mpr hv⟩

theorem arc_lower [Fintype M] [Nonempty M] (hf : dial f) (hb : Function.Surjective b)
    (h : bladeFits online (arcWorld f b) M K L E) : arcValue (1/Fintype.card M)≤E := by
  apply arc_toll hf hb h (one_step Fintype.card_pos)
  intro D G hg ht hd hc
  have he := mesh_lower ht.1 hc hd.1
  rw [hf.2.2.1,hf.2.2.2,sub_zero] at he
  exact (div_le_iff₀ (by exact_mod_cast (Fintype.card_pos (α:=M)) :
    0<(Fintype.card M:ℝ))).mpr he

end ArcFloor

section ArcCodes

variable {I M K L : Type}
variable {D E x y u : ℝ} {θ : List I → ℝ} {online : Bool}
  {f p : ℝ → ℝ} {b : I → Bool} {G : Finset ℝ}

variable [Fintype M] [Fintype K] [Fintype L]

theorem arc_fin {n : ℕ} (hn : 0<n) (hh : n≤Fintype.card M)
    (h : arcCenters online θ (Fin n) D) : arcCenters online θ M D := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n)≤Fintype.card M from (Fintype.card_fin _).trans_le hh)
  exact lift_centers i h

variable [Nonempty M]

theorem arc_terminal (hf : dial f) (b : I → Bool)
    (hk : 2*Fintype.card M≤Fintype.card K) (hl : 4≤Fintype.card L) :
    bladeFits false (arcWorld f b) M K L (arcValue (1/Fintype.card M)) := by
  have hm : 0<(Fintype.card M:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=M))
  have hh (w : List I) : f (axisAt b w).val<0+1/Fintype.card M*Fintype.card M := by
    rw [div_mul_cancel₀ _ hm.ne',zero_add,←hf.2.2.2]
    exact hf.1 (axisAt b w).property atOne (axis_lt _ _)
  choose z hz using fun w => line_intervals (one_div_pos.mpr hm)
    (dial_unit hf (axisAt b w).property).1 (hh w)
  apply (dial_exact (one_step Fintype.card_pos) hf hk hl).mpr
  exact arc_fin Fintype.card_pos le_rfl ⟨z,fun i => 0+(i.val+1/2:ℝ)*(1/Fintype.card M),
    fun he => (Bool.false_ne_true he).elim,hz⟩

theorem arc_terminal_iff (hf : dial f) (hb : Function.Surjective b)
    (hk : 2*Fintype.card M≤Fintype.card K) (hl : 4≤Fintype.card L) :
    bladeFits false (arcWorld f b) M K L E ↔ arcValue (1/Fintype.card M)≤E :=
  ⟨arc_lower hf hb,vector_budget_mono (arc_terminal hf b hk hl)⟩

theorem id_dial : dial id :=
  ⟨fun _ _ _ _ h => h,continuousOn_id,rfl,rfl⟩

theorem arc_identity (b : I → Bool)
    (hk : 2*Fintype.card M≤Fintype.card K) (hl : 4≤Fintype.card L) :
    bladeFits true (arcWorld id b) M K L (arcValue (1/Fintype.card M)) := by
  apply (dial_exact (one_step Fintype.card_pos) id_dial hk hl).mpr
  let z := axisBin b (Fintype.card_pos (α:=M))
  refine arc_fin Fintype.card_pos le_rfl
    ⟨_,fun i => (binAim i).val,fun _ => ⟨z,rfl⟩,fun w => ?_⟩
  change |(axisAt b w).val-(binAim _).val|≤_
  rw [abs_sub_comm,div_div]
  rw [mul_comm (Fintype.card M:ℝ) 2]
  have ht := bin_accuracy (bin_propagate b (Fintype.card_pos (α:=M)) w)
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rw [sq_abs];exact ht)

theorem arc_identity_iff (hb : Function.Surjective b)
    (hk : 2*Fintype.card M≤Fintype.card K) (hl : 4≤Fintype.card L) :
    bladeFits true (arcWorld id b) M K L E ↔ arcValue (1/Fintype.card M)≤E :=
  ⟨arc_lower id_dial hb,vector_budget_mono (arc_identity b hk hl)⟩

end ArcCodes

section ArcFamily

variable {I M K L : Type}
variable {D E x y u : ℝ} {θ : List I → ℝ} {online : Bool}
  {f p : ℝ → ℝ} {b : I → Bool} {G : Finset ℝ}

theorem arc_continuous (T : VectorTest Bool) :
    Continuous (fun x => bladeCost (shortPoint x) T) := by
  have hh : Continuous (fun x => (shortPoint x).v) := by
    have hv : Continuous (fun x : ℝ => fun i : Bool => if i then sin x else cos x) := by
      apply continuous_pi
      intro i
      cases i <;> simp <;> fun_prop
    exact (PiLp.continuous_toLp 2 _).comp hv
  simp only [←clear_cost_eq,fog_decomposition,fair,fogSlice,fog_expanded,clear_mean_eq]
  fun_prop

def arcPanels (M K L : Type) (E : ℝ) :=
  ∃ T : VectorTables Bool M K L,∀ x,unitPt x →
    ∃ m,bladeCost (shortPoint x) (vectorRow T m)≤E

theorem arc_all_angles [Fintype M] (hf : dial f) (hb : Function.Surjective b)
    (ht : bladeFits online (arcWorld f b) M K L E) : arcPanels M K L E := by
  obtain ⟨z,T,_,ht⟩ := ht
  obtain ⟨a,ha⟩ := hb.hasRightInverse
  refine ⟨T,fun x hx => ?_⟩
  obtain ⟨t,hu,rfl⟩ := intermediate_value_Icc zero_le_one hf.2.1
    (show x∈Set.Icc (f 0) (f 1) by rw [hf.2.2.1,hf.2.2.2];exact hx)
  let S := fun m => {r | r∈Set.Icc (0:ℝ) 1 ∧ bladeCost (shortPoint (f r)) (vectorRow T m)≤E}
  have hs : IsClosed (⋃ m,S m) := isClosed_iUnion_of_finite fun m =>
    isClosed_Icc.isClosed_le ((arc_continuous (vectorRow T m)).comp_continuousOn hf.2.1)
      continuousOn_const
  have hh : t∈⋃ m,S m := by
    refine dense_extend (Or.inr rfl : enabled false true) hs (fun w _ => ?_) hu
    rw [←path_coord ha]
    exact Set.mem_iUnion.mpr ⟨z (pathAxis a w),(axisAt b (pathAxis a w)).property,ht _⟩
  obtain ⟨m,_,hm⟩ := Set.mem_iUnion.mp hh
  exact ⟨m,hm⟩

theorem terminal_angles [Fintype M] (hf : dial f) (hb : Function.Surjective b) :
    bladeFits false (arcWorld f b) M K L E ↔ arcPanels M K L E := by
  refine ⟨arc_all_angles hf hb,fun h => ?_⟩
  obtain ⟨T,ht⟩ := h
  choose z hz using fun w => ht _ (dial_unit hf (axisAt b w).property)
  exact ⟨z,T,fun he => (Bool.false_ne_true he).elim,hz⟩

theorem equal_arc_panels [Fintype M] (hf : dial f) (hp : dial p) (hb : Function.Surjective b) :
    bladeFits false (arcWorld f b) M K L E ↔ bladeFits false (arcWorld p b) M K L E :=
  (terminal_angles hf hb).trans (terminal_angles hp hb).symm

theorem equal_arc_scores (x y : ℝ) (a : Direction) (v : PanelCmd Bool) (q : Bool) :
    fogScore (seen (shortPoint x)) a v q=fogScore (seen (shortPoint y)) a v q :=
  (fixed_norm_iff _ _ (shortPoint 0)).mpr (by rw [seen_mean,seen_mean,Facing.norm,Facing.norm]) a v q

end ArcFamily

end Feedback

#print axioms Feedback.short_inner
#print axioms Feedback.angle_distance
#print axioms Feedback.unit_delta
#print axioms Feedback.sin_half
#print axioms Feedback.arc_increases
#print axioms Feedback.arc_le_iff
#print axioms Feedback.arc_two
#print axioms Feedback.arc_ball
#print axioms Feedback.exists_axis_radius
#print axioms Feedback.arc_compress
#print axioms Feedback.arc_supply
#print axioms Feedback.arc_stage
#print axioms Feedback.dial_unit
#print axioms Feedback.dial_exact
#print axioms Feedback.angle_convex
#print axioms Feedback.arc_mesh
#print axioms Feedback.lift_centers
#print axioms Feedback.arc_span
#print axioms Feedback.arc_online_iff
#print axioms Feedback.arc_reverse
#print axioms Feedback.arc_toll
#print axioms Feedback.one_step
#print axioms Feedback.arc_lower
#print axioms Feedback.arc_fin
#print axioms Feedback.arc_terminal
#print axioms Feedback.arc_terminal_iff
#print axioms Feedback.id_dial
#print axioms Feedback.arc_identity
#print axioms Feedback.arc_identity_iff
#print axioms Feedback.arc_continuous
#print axioms Feedback.arc_all_angles
#print axioms Feedback.terminal_angles
#print axioms Feedback.equal_arc_panels
#print axioms Feedback.equal_arc_scores
