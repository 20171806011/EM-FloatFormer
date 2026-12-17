import TwoAnalyticFamily

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section EventCover

variable {x y a b t δ σ μ B : ℝ} {n i j k m p : ℕ} {e z : ℕ → ℝ} {G : Finset ℝ}
variable {f : ℝ → ℝ}
variable {J H I M K U : Type} [Fintype J] [Fintype H] [Fintype M] [Fintype K] [Fintype U]
variable {W : Action → Fog J H} {s : I → Bool} {g : ℝ → ℝ}
variable {u v : Fin (n-1) → ℝ} {a₀ : Facing J}

def tubeCompatible (n k m : ℕ) (u : Fin (n-1) → ℝ) :=
  inSettings u ∧ ∃ c : TraceCode n k,jointTrace c.1 m ∧
    alignedTrace n k (traceWidth n k) (perturbed n u) c

theorem tubeCompatible_of_fits {hn : 2≤n} (hb : Function.Surjective s) (hk : Fintype.card K=n+1)
    (h : settingFits hn a₀ s M K U k u) : tubeCompatible n k (Fintype.card M) u :=
  ⟨by obtain ⟨hu,_⟩ := h;exact hu,setting_trace hb hk h⟩

theorem tubeCompatible_mono {l : ℕ} (h : tubeCompatible n k m u) (hm : m≤l) :
    tubeCompatible n k l u := by
  obtain ⟨hu,c,⟨G,hg,hf,he,hc⟩,ha⟩ := h
  exact ⟨hu,c,⟨G,hg,hf,he.trans hm,hc⟩,ha⟩

def traceOpen {p : ℕ} (S : Finset (Fin p → ℝ)) (k : ℕ) : Set (Fin p → ℝ) :=
  ⋃ v∈S,⋂ i,{u | |u i-v i|<pix k^2/8}

theorem trace_open {p : ℕ} (S : Finset (Fin p → ℝ)) (k : ℕ) : IsOpen (traceOpen S k) := by
  refine isOpen_iUnion (fun v => isOpen_iUnion (fun _ => isOpen_iInter_of_finite (fun i => ?_)))
  exact isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const

theorem trace_inside {p : ℕ} {S : Finset (Fin p → ℝ)} {w : Fin p → ℝ} :
    w∈traceOpen S k ↔ ∃ v∈S,∀ i,|w i-v i|<pix k^2/8 := by simp [traceOpen]

theorem tubeCompatible_boxes (hn : 2≤n) (k m : ℕ) :
    ∃ S : Finset (Fin (n-1) → ℝ),S.card≤traceBudget n k m ∧
      ∀ u,tubeCompatible n k m u → u∈traceOpen S k := by
  classical
  obtain ⟨S,hs,hc⟩ := trace_universe n k m
  have hv (c : TraceCode n k) : ∃ v : Fin (n-1) → ℝ,
      ∀ u,inSettings u → alignedTrace n k (traceWidth n k) (perturbed n u) c →
      ∀ i,|u i-v i|≤pix k^2/16 := by
    by_cases h : ∃ v : Fin (n-1) → ℝ,alignedTrace n k (traceWidth n k) (perturbed n v) c
    · obtain ⟨v,hv⟩ := h
      exact ⟨v,fun _ hu he => trace_diameter hn hu he hv⟩
    exact ⟨fun _ => 0,fun u _ he => (h ⟨u,he⟩).elim⟩
  choose v hv using hv
  refine ⟨S.image v,Finset.card_image_le.trans hs,?_⟩
  rintro u ⟨hu,c,hh,he⟩
  exact trace_inside.mpr ⟨_,Finset.mem_image.mpr ⟨c,hc c hh,rfl⟩,fun i =>
    (hv c u hu he i).trans_lt (by linarith only [sq_pos_of_pos (pix_pos k)])⟩

end EventCover

section MeshCounts

variable {n k N m p r a b : ℕ} {S : Finset (Fin p → ℝ)} {v : Fin p → ℝ}

def meshCount (k : ℕ) := 2^(2*k)
abbrev TestMesh (p k : ℕ) := Fin p → Fin (meshCount k)

def meshPoint (p k : ℕ) (w : TestMesh p k) (i : Fin p) := (w i).val*pix k^2

theorem mesh_positive (k : ℕ) : 0<meshCount k := by unfold meshCount;positivity

theorem mesh_ratio (hk : k≤N) : meshCount k*meshCount (N-k)=meshCount N := by
  rw [meshCount,meshCount,meshCount,←pow_add,←mul_add,Nat.add_sub_of_le hk]

theorem mesh_unit (k : ℕ) : (meshCount k:ℝ)*pix k^2=1 := by
  unfold meshCount
  push_cast
  rw [mul_comm 2 k,pow_mul,←mul_pow,pix_mul,one_pow]

theorem mesh_step (hk : k≤N) : (meshCount (N-k):ℝ)*pix N^2=pix k^2 := by
  have hh : (0:ℝ)<meshCount k := by exact_mod_cast mesh_positive k
  apply mul_left_cancel₀ hh.ne'
  rw [←mul_assoc,←Nat.cast_mul,mesh_ratio hk,mesh_unit,mesh_unit]

theorem mesh_settings (w : TestMesh (n-1) k) : inSettings (meshPoint (n-1) k w) := by
  intro i
  have hh : ((w i).val:ℝ)≤meshCount k := by exact_mod_cast (w i).isLt.le
  exact ⟨by unfold meshPoint;positivity,(mul_le_mul_of_nonneg_right hh
    (sq_nonneg (pix k))).trans_eq (mesh_unit k)⟩

theorem mesh_collision {x : ℝ} (hk : k≤N)
    (ha : |a*pix N^2-x|<pix k^2/8) (hb : |b*pix N^2-x|<pix k^2/8)
    (he : a%meshCount (N-k)=b%meshCount (N-k)) (hl : a≤b) : a=b := by
  by_contra h
  have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt (lt_of_le_of_ne hl h))
    ((Nat.modEq_iff_dvd' hl).mp he)
  have hn : (meshCount (N-k):ℝ)+a≤b := by
    exact_mod_cast (show meshCount (N-k)+a≤b by omega)
  linarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg (pix N)),mesh_step hk,
    abs_lt.mp ha,abs_lt.mp hb,sq_pos_of_pos (pix_pos k)]

def meshResidue (p k N : ℕ) (w : TestMesh p N) : TestMesh p (N-k) :=
  fun i => ⟨_,Nat.mod_lt (w i).val (mesh_positive _)⟩

def meshNear (k N : ℕ) (v : Fin p → ℝ) :=
  Finset.univ.filter fun w : TestMesh p N => ∀ i,|meshPoint p N w i-v i|<pix k^2/8

theorem mesh_box (hk : k≤N) (v : Fin p → ℝ) :
    (meshNear k N v).card≤meshCount (N-k)^p := by
  have hi : Set.InjOn (meshResidue p k N) ↑(meshNear k N v) := by
    intro u hu w hw he
    funext i
    apply Fin.ext
    have hh : (u i).val%meshCount (N-k)=(w i).val%meshCount (N-k) :=
      congrArg Fin.val (congrFun he i)
    have ha := (Finset.mem_filter.mp hu).2 i
    have hb := (Finset.mem_filter.mp hw).2 i
    rcases le_total (u i).val (w i).val with hl|hl
    · exact mesh_collision hk ha hb hh hl
    exact (mesh_collision hk hb ha hh.symm hl).symm
  rw [←Finset.card_image_of_injOn hi]
  exact (Finset.card_le_univ _).trans_eq (by rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin])

end MeshCounts

section MeshBudget

variable {n k N m p r a b : ℕ} {S : Finset (Fin p → ℝ)} {v : Fin p → ℝ}

def meshEvent (k N : ℕ) (S : Finset (Fin p → ℝ)) :=
  S.biUnion (meshNear k N)

theorem mesh_event {w : TestMesh p N} :
    w∈meshEvent k N S ↔ meshPoint p N w∈traceOpen S k := by
  rw [meshEvent,Finset.mem_biUnion,trace_inside]
  simp [meshNear]

theorem mesh_volume (hk : k≤N) (S : Finset (Fin p → ℝ)) :
    (meshEvent k N S).card * meshCount k^p ≤ S.card * meshCount N^p := by
  have hh : (meshEvent k N S).card≤ S.card*meshCount (N-k)^p :=
    path_card_union (fun v _ => mesh_box hk v)
  apply (Nat.mul_le_mul_right _ hh).trans
  rw [mul_assoc,←mul_pow,mul_comm (meshCount (N-k)),mesh_ratio hk]

theorem mesh_single (hn : 2≤n) (k m : ℕ) :
    ∃ S : Finset (TestMesh (n-1) k),S.card≤traceBudget n k m ∧
      ∀ w,tubeCompatible n k m (meshPoint (n-1) k w) → w∈S := by
  obtain ⟨T,he,hh⟩ := tubeCompatible_boxes hn k m
  refine ⟨meshEvent k k T,?_,fun w hw => mesh_event.mpr (hh _ hw)⟩
  exact (le_of_mul_le_mul_right (mesh_volume (le_refl k) T)
    (pow_pos (mesh_positive _) _)).trans he

def packWeight (k : ℕ) := (k+1)*(k+2)
def tooCheap (n k m : ℕ) := traceBudget n k m*packWeight k≤meshCount k^(n-1)

theorem cheap_capped (h : tooCheap n k m) : m≤meshCount k^(n-1) := by
  unfold tooCheap traceBudget traceAllowance bandCount packWeight at h
  apply le_trans _ h
  exact (Nat.lt_two_pow_self (n:=m)).le.trans
    ((Nat.le_mul_of_pos_left _ (by positivity)).trans
      ((Nat.le_mul_of_pos_right _ (by positivity)).trans
        (Nat.le_mul_of_pos_right _ (by positivity))))

theorem cheap_covered (hn : 2≤n) (k : ℕ) :
    ∃ S : Finset (Fin (n-1) → ℝ), S.card*packWeight k≤meshCount k^(n-1) ∧
      ∀ m u,tooCheap n k m → tubeCompatible n k m u → u∈traceOpen S k := by
  classical
  by_cases h : ∃ m,tooCheap n k m
  · obtain ⟨m,hm⟩ := h
    let r := Nat.findGreatest (tooCheap n k) (meshCount k^(n-1))
    have hr : tooCheap n k r := Nat.findGreatest_spec (cheap_capped hm) hm
    obtain ⟨S,hs,hh⟩ := tubeCompatible_boxes hn k r
    exact ⟨S,(Nat.mul_le_mul_right _ hs).trans hr,fun _ _ h₁ h₂ =>
      hh _ (tubeCompatible_mono h₂ (Nat.le_findGreatest (cheap_capped h₁) h₁))⟩
  exact ⟨∅,by simp,fun m _ hm _ => (h ⟨m,hm⟩).elim⟩

end MeshBudget

section Fractions

variable {n k N m p r a b : ℕ} {S : Finset (Fin p → ℝ)} {v : Fin p → ℝ}

theorem mesh_probability (hk : k≤N)
    (hs : S.card*packWeight k≤meshCount k^p) :
    ((meshEvent k N S).card:ℝ)≤(meshCount N:ℝ)^p/(packWeight k:ℝ) := by
  have hp : 0<packWeight k := by unfold packWeight;positivity
  apply (le_div_iff₀ (by exact_mod_cast hp : (0:ℝ)<packWeight k)).mpr
  suffices (meshEvent k N S).card*packWeight k≤meshCount N^p by exact_mod_cast this
  apply le_of_mul_le_mul_right _ (pow_pos (mesh_positive k) p)
  have he := mesh_volume hk S
  calc
    _ = (meshEvent k N S).card*meshCount k^p*packWeight k := by ring
    _ ≤ S.card*meshCount N^p*packWeight k := Nat.mul_le_mul_right _ he
    _ = meshCount N^p*(S.card*packWeight k) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hs

theorem weight_difference (C : ℝ) (k : ℕ) :
    C/(packWeight k:ℝ)=C/(k+1)-C/((k+1:ℕ)+1:ℝ) := by
  unfold packWeight
  push_cast
  field_simp
  ring

theorem fraction_sum (C : ℝ) (hc : 0<C) (N : ℕ) :
    ∑ k∈Finset.range (N+1), C/(packWeight k:ℝ)<C := by
  have hh := Finset.sum_range_sub' (fun k : ℕ => C/(k+1:ℝ)) (N+1)
  have he : (∑ k∈Finset.range (N+1), C/(packWeight k:ℝ))=C-C/((N+1:ℕ)+1:ℝ) := by
    simp only [weight_difference]
    simpa only [Nat.cast_zero,zero_add,div_one] using hh
  rw [he]
  exact sub_lt_self _ (by positivity)

theorem mesh_evades {S : ℕ → Finset (Fin p → ℝ)}
    (hs : ∀ k,(S k).card*packWeight k≤meshCount k^p) (N : ℕ) :
    ∃ w : TestMesh p N,∀ k≤N,meshPoint p N w∉traceOpen (S k) k := by
  let A := fun k => meshEvent k N (S k)
  let T := (Finset.range (N+1)).biUnion A
  have ht : T.card<meshCount N^p := by
    apply lt_of_le_of_lt Finset.card_biUnion_le
    have hh : (∑ k∈Finset.range (N+1),((A k).card:ℝ)) < (meshCount N:ℝ)^p := by
      have hp : (0:ℝ)<meshCount N := by exact_mod_cast mesh_positive N
      exact lt_of_le_of_lt (Finset.sum_le_sum (fun k hk =>
        mesh_probability (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) (hs k)))
        (fraction_sum _ (pow_pos hp p) N)
    exact_mod_cast hh
  have hu : T≠Finset.univ := by
    intro he
    rw [he,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at ht
    exact (lt_irrefl _ ht)
  by_contra! h
  apply hu
  exact Finset.eq_univ_of_forall (fun w => by
    obtain ⟨k,hk,he⟩ := h w
    exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le hk),
      mesh_event.mpr he⟩)

end Fractions

section FixedSettings

variable {x y a b t δ σ μ B : ℝ} {n i j k m p : ℕ} {e z : ℕ → ℝ} {G : Finset ℝ}
variable {f : ℝ → ℝ}
variable {J H I M K U : Type} [Fintype J] [Fintype H] [Fintype M] [Fintype K] [Fintype U]
variable {W : Action → Fog J H} {s : I → Bool} {g : ℝ → ℝ}
variable {u v : Fin (n-1) → ℝ} {a₀ : Facing J}

theorem compact_evades {S : ℕ → Finset (Fin (n-1) → ℝ)}
    (hs : ∀ k,(S k).card*packWeight k≤meshCount k^(n-1)) :
    ∃ u : Fin (n-1) → ℝ,inSettings u ∧ ∀ k,u∉traceOpen (S k) k := by
  by_contra! h
  let X := Set.Icc (0 : Fin (n-1) → ℝ) 1
  have hc : IsCompact X := isCompact_Icc
  let A := fun k => traceOpen (S k) k
  have hh : X⊆⋃ k,A k := by
    intro u hu
    exact Set.mem_iUnion.mpr (h u (fun i => ⟨hu.1 i,hu.2 i⟩))
  obtain ⟨T,ht⟩ := hc.elim_finite_subcover A (fun _ => trace_open _ _) hh
  obtain ⟨w,hw⟩ := mesh_evades hs (T.sup id)
  have hg := mesh_settings (n:=n) w
  have hx : meshPoint _ _ w∈X := ⟨fun i => (hg i).1,fun i => (hg i).2⟩
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (ht hx)
  obtain ⟨he,ha⟩ := Set.mem_iUnion.mp hk
  exact hw k (Finset.le_sup (f:=id) he) ha

def hardSettings (n : ℕ) (u : Fin (n-1) → ℝ) :=
  inSettings u ∧ ∀ k m,tubeCompatible n k m u → ¬tooCheap n k m

theorem one_hard_setting (hn : 2≤n) : ∃ u,hardSettings n u := by
  choose S hs he using cheap_covered hn
  obtain ⟨u,hu,h⟩ := compact_evades (n:=n) hs
  exact ⟨u,hu,fun k m ht hm => h k (he k m u hm ht)⟩

theorem hard_price {hn : 2≤n} (hu : hardSettings n u)
    (hb : Function.Surjective s) (hk : Fintype.card K=n+1)
    (h : settingFits hn a₀ s M K U k u) :
    meshCount k^(n-1)<traceBudget n k (Fintype.card M)*packWeight k :=
  lt_of_not_ge (hu.2 k _ (tubeCompatible_of_fits hb hk h))

theorem grid_fraction (hn : 2≤n) (k m : ℕ) :
    ∃ S : Finset (TestMesh (n-1) k),S.card≤traceBudget n k m ∧
      ∀ w∉S,¬tubeCompatible n k m (meshPoint (n-1) k w) := by
  obtain ⟨S,hs,he⟩ := mesh_single hn k m
  exact ⟨S,hs,fun w h hh => h (he w hh)⟩

end FixedSettings

section ExactSlope

variable {x y a b t δ σ μ B : ℝ} {n i j k m p : ℕ} {e z : ℕ → ℝ} {G : Finset ℝ}
variable {f : ℝ → ℝ}
variable {J H I M K U : Type} [Fintype J] [Fintype H] [Fintype M] [Fintype K] [Fintype U]
variable {W : Action → Fog J H} {s : I → Bool} {g : ℝ → ℝ}
variable {u v : Fin (n-1) → ℝ} {a₀ : Facing J}

def streamSlope (n : ℕ) := 2*(n-1)-freeCount n

def streamLoss (n k : ℕ) :=
  (Nat.log2 (streamSlope n*k+1)+1)*(2*(n-1))+2*freeCount n+
    2*(Nat.log2 (k+2)+1)

theorem free_count (hn : 2≤n) : 1≤freeCount n ∧ freeCount n≤n-1 := by
  unfold freeCount
  split <;> omega

theorem slope_count (hn : 2≤n) :
    streamSlope n+freeCount n=2*(n-1) ∧ n-1≤streamSlope n := by
  have ht := free_count hn
  unfold streamSlope
  omega

theorem band_limit (k : ℕ) : bandCount k≤2^(k+2) := by
  have he : 0<(2:ℕ)^k := by positivity
  rw [bandCount,pow_add];omega

theorem pack_limit (k : ℕ) : packWeight k≤2^(2*(Nat.log2 (k+2)+1)) := by
  have he := Nat.lt_log2_self (n:=k+2)
  rw [mul_comm 2,pow_mul,pow_two]
  exact Nat.mul_le_mul (by omega : k+1≤2^(Nat.log2 (k+2)+1)) he.le

theorem cost_bits (hm : m≤streamSlope n*k) :
    traceBudget n k m*packWeight k≤2^(m+freeCount n*k+streamLoss n k) := by
  have he : m+1≤2^(Nat.log2 (streamSlope n*k+1)+1) :=
    (Nat.succ_le_succ hm).trans (Nat.lt_log2_self (n:=streamSlope n*k+1)).le
  apply le_trans (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul_right (2^m) (Nat.pow_le_pow_left he (2*(n-1))))
      (Nat.pow_le_pow_left (band_limit k) (freeCount n))) (pack_limit k))
  rw [←pow_mul,←pow_mul,←pow_add,←pow_add,←pow_add]
  unfold streamLoss
  exact le_of_eq (by congr 1;ring)

theorem slope_error (hn : 2≤n) (h : ¬tooCheap n k m) :
    streamSlope n*k<m+streamLoss n k := by
  by_contra! hh
  apply h
  apply (cost_bits (by omega : m≤streamSlope n*k)).trans
  rw [meshCount,←pow_mul]
  apply Nat.pow_le_pow_right (by norm_num)
  have he : streamSlope n*k+freeCount n*k=2*k*(n-1) := by
    rw [←add_mul,(slope_count hn).1];ring
  omega

theorem fixed_bound {hn : 2≤n} (hu : hardSettings n u)
    (hb : Function.Surjective s) (hk : Fintype.card K=n+1)
    (h : settingFits hn a₀ s M K U k u) :
    streamSlope n*k<Fintype.card M+streamLoss n k :=
  slope_error hn (hu.2 k _ (tubeCompatible_of_fits hb hk h))

end ExactSlope

end Feedback

#print axioms Feedback.tubeCompatible_of_fits
#print axioms Feedback.tubeCompatible_mono
#print axioms Feedback.trace_open
#print axioms Feedback.trace_inside
#print axioms Feedback.tubeCompatible_boxes
#print axioms Feedback.mesh_positive
#print axioms Feedback.mesh_ratio
#print axioms Feedback.mesh_unit
#print axioms Feedback.mesh_step
#print axioms Feedback.mesh_settings
#print axioms Feedback.mesh_collision
#print axioms Feedback.mesh_box
#print axioms Feedback.mesh_event
#print axioms Feedback.mesh_volume
#print axioms Feedback.mesh_single
#print axioms Feedback.cheap_capped
#print axioms Feedback.cheap_covered
#print axioms Feedback.mesh_probability
#print axioms Feedback.weight_difference
#print axioms Feedback.fraction_sum
#print axioms Feedback.mesh_evades
#print axioms Feedback.compact_evades
#print axioms Feedback.one_hard_setting
#print axioms Feedback.hard_price
#print axioms Feedback.grid_fraction
#print axioms Feedback.free_count
#print axioms Feedback.slope_count
#print axioms Feedback.band_limit
#print axioms Feedback.pack_limit
#print axioms Feedback.cost_bits
#print axioms Feedback.slope_error
#print axioms Feedback.fixed_bound
