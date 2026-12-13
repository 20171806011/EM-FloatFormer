import TwoThirdOptimum

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section SingleWarp

variable {J : Type} [Fintype J]
variable {f : ℝ → ℝ} {x y t σ δ : ℝ} {G : Finset ℝ} {same : Bool}
variable {L R c d C p q : ℝ}
variable {z Q : ℕ → ℝ} {I : Type} {b : I → Bool}
variable {M K U : Type} [Fintype M] [Fintype K] [Fintype U]
variable {H : Type} [Fintype H] {W : Action → Fog J H} {online : Bool} {n m : ℕ}
variable {r a h D P : ℝ} {A : Chart (Cell G) K} {hg : CutsIn G}

def warpRoot (d : ℝ) := (1-√(1-d))^2
def warpShift (d : ℝ) := min (warpRoot d) ((1-d)/2)
def warpCost (d : ℝ) := ((d+warpShift d)^2+(1-warpShift d)^2)/2

theorem warp_square (hd : unitPt d) : (d+warpRoot d)^2=4*warpRoot d := by
  have hh := sq_sqrt (sub_nonneg.mpr hd.2)
  have he : d+warpRoot d=2*(1-√(1-d)) := by unfold warpRoot;linarith only [hh]
  rw [he,warpRoot]
  ring

theorem warp_limits (hd : unitPt d) :
    0≤warpShift d ∧ warpShift d≤d ∧ warpShift d≤(1-d)/2 := by
  have hh := sq_sqrt (sub_nonneg.mpr hd.2)
  have hl := Real.sqrt_nonneg (1-d)
  have hu : √(1-d)≤1 := le_of_sq_le_sq (by linarith only [hh,hd.1]) zero_le_one
  exact ⟨le_min (sq_nonneg _) (by linarith only [hd.2]),(min_le_left _ _).trans
    (show warpRoot d≤d by unfold warpRoot;linarith only [hh,mul_le_of_le_one_right hl hu]),
    min_le_right _ _⟩

theorem warp_balance (hd : unitPt d) : 4*warpShift d≤(d+warpShift d)^2 := by
  have hh := warp_square hd
  have he : warpShift d≤warpRoot d := min_le_left _ _
  have hl := (warp_limits hd).2.2
  have hu : warpRoot d≤1 := by
    have h := sq_sqrt (sub_nonneg.mpr hd.2)
    unfold warpRoot
    have h' : √(1-d)≤1 := le_of_sq_le_sq (by linarith only [h,hd.1]) zero_le_one
    linarith only [mul_le_of_le_one_right (Real.sqrt_nonneg (1-d)) h',Real.sqrt_nonneg (1-d)]
  linarith only [hh,mul_nonneg (sub_nonneg.mpr he)
    (show 0≤4-2*d-warpShift d-warpRoot d by linarith only [hl,hu,hd.2])]

theorem warp_range (hd : unitPt d) : unitPt (warpCost d) := by
  obtain ⟨hl,_,hu⟩ := warp_limits hd
  have hh := hd.1
  unfold warpCost
  exact ⟨by positivity,by
    linarith only [pow_le_pow_left₀ (add_nonneg hh hl)
      (show d+warpShift d≤1 by linarith only [hu,hd.2]) 2,
      pow_le_pow_left₀ (show 0≤1-warpShift d by linarith only [hu,hh])
        (show 1-warpShift d≤1 by linarith only [hl]) 2]⟩

theorem single_end : warpCost 1=1 := by norm_num [warpCost,warpShift,warpRoot]

theorem warp_zero : warpCost 0=1/2 := by norm_num [warpCost,warpShift,warpRoot]

def splitLenses (p q r y C : ℝ) :=
  lens p q (-1)≤C ∧ lens p q y≤C ∧ lens p r y≤C ∧ lens p r 1≤C

theorem warp_split (hd : unitPt d) :
    splitLenses (-warpShift d) (d-1+warpShift d) 1 d (warpCost d) := by
  have hb := warp_balance hd
  obtain ⟨hl,he,_⟩ := warp_limits hd
  unfold splitLenses lens warpCost
  exact ⟨le_of_eq (by ring),le_of_eq (by ring),by
    linarith only [mul_nonneg (sub_nonneg.mpr he)
      (show 0≤2-d-warpShift d by linarith only [hd.2,he])],by linarith only [hb]⟩

end SingleWarp

section WarpLower

variable {J : Type} [Fintype J]
variable {f : ℝ → ℝ} {x y t σ δ : ℝ} {G : Finset ℝ} {same : Bool}
variable {L R c d C p q : ℝ}
variable {z Q : ℕ → ℝ} {I : Type} {b : I → Bool}
variable {M K U : Type} [Fintype M] [Fintype K] [Fintype U]
variable {H : Type} [Fintype H] {W : Action → Fog J H} {online : Bool} {n m : ℕ}
variable {r a h D P : ℝ} {A : Chart (Cell G) K} {hg : CutsIn G}

theorem split_lower (hd : unitPt d)
    (hl : lens p q (-1)≤C) (ha : lens p q d≤C) (hr : lens p r 1≤C) : warpCost d≤C := by
  obtain ⟨h₁,h₂,h₃⟩ := warp_limits hd
  unfold warpCost
  rcases le_total ((1-d)/2) (warpRoot d) with he|he
  · rw [warpShift,min_eq_right he]
    unfold lens at hl ha
    linarith only [hl,ha,sq_nonneg (2*p+1-d),sq_nonneg (2*q+1-d)]
  have hh : (d+warpShift d)^2=4*warpShift d := by
    rw [warpShift,min_eq_left he]
    exact warp_square hd
  rcases le_total p (-warpShift d) with hu|hu
  · have hv := pow_le_pow_left₀ (show 0≤1+warpShift d by linarith only [h₁])
      (show 1+warpShift d≤1-p by linarith only [hu]) 2
    unfold lens at hr
    linarith only [hh,hv,hr,sq_nonneg (1-r)]
  rcases le_total d p with hi|hi
  · have hv := pow_le_pow_left₀ (show 0≤1+warpShift d by linarith only [h₁])
      (show 1+warpShift d≤1+p by linarith only [hi,h₂]) 2
    unfold lens at hl
    linarith only [hh,hv,hl,sq_nonneg (1+q)]
  have hs : outerBill (-d) (-p)≤C := by
    apply erase_outer (neg_le_neg hi) (by linarith only [hu,h₂,hd.2]) (p:= -q)
    · rw [←lens_sign,neg_neg,neg_neg,lens_symm]
      exact hl
    rw [lens_sign,lens_symm]
    exact ha
  unfold outerBill at hs
  linarith only [hs,mul_nonneg (sub_nonneg.mpr hu)
    (show 0≤1-d+p-warpShift d by linarith only [hu,h₃])]

theorem split_reflect (h : splitLenses p q r y C) :
    splitLenses (-p) (-r) (-q) (-y) C := by
  refine ⟨(lens_sign p r 1).trans_le h.2.2.2,(lens_sign p r y).trans_le h.2.2.1,
    (lens_sign p q y).trans_le h.2.1,?_⟩
  rw [←lens_sign,neg_neg,neg_neg]
  exact h.1

theorem lenses_bound (hy : unitPt |y|) (h : splitLenses p q r y C) : warpCost |y|≤C := by
  rcases le_total 0 y with he|he
  · rw [abs_of_nonneg he] at hy ⊢
    exact split_lower hy h.1 h.2.1 h.2.2.2
  rw [abs_of_nonpos he] at hy ⊢
  have hh := split_reflect h
  exact split_lower hy hh.1 hh.2.1 hh.2.2.2

theorem warp_mono (hx : unitPt x) (hy : unitPt y) (h : x≤y) :
    warpCost x≤warpCost y := by
  have hh := warp_split hy
  exact split_lower hx hh.1 (lens_interval hh.1 hh.2.1 ⟨by linarith only [hx.1],h⟩)
    hh.2.2.2

theorem warp_for_sign (hy : unitPt |y|) :
    ∃ p q r,splitLenses p q r y (warpCost |y|) := by
  have hh := warp_split hy
  rcases le_total 0 y with he|he
  · rw [abs_of_nonneg he] at hh ⊢
    exact ⟨_,_,_,hh⟩
  have hv := split_reflect hh
  rw [abs_of_nonpos he,neg_neg y] at hv
  rw [abs_of_nonpos he]
  exact ⟨_,_,_,hv⟩

end WarpLower

section Tripod

variable {J : Type} [Fintype J]
variable {f : ℝ → ℝ} {x y t σ δ : ℝ} {G : Finset ℝ} {same : Bool}
variable {L R c d C p q : ℝ}
variable {z Q : ℕ → ℝ} {I : Type} {b : I → Bool}
variable {M K U : Type} [Fintype M] [Fintype K] [Fintype U]
variable {H : Type} [Fintype H] {W : Action → Fog J H} {online : Bool} {n m : ℕ}
variable {r a h D P : ℝ} {A : Chart (Cell G) K} {hg : CutsIn G}

theorem narrow_label (A : Chart (Cell G) K) (hk : Fintype.card K=3) :
    ∃ z,∀ j k,(A.owner j).2=z → (A.owner k).2=z → j=k := by
  let S (z : Bool) := Finset.univ.filter fun j => (A.owner j).2=z
  have hs : Disjoint (S false) (S true) := by simp [Finset.disjoint_left,S]
  have hh := apart_card hs
  obtain ⟨z,hz⟩ : ∃ z,(S z).card≤1 := by
    by_cases h : (S false).card≤1
    · exact ⟨_,h⟩
    exact ⟨true,by omega⟩
  refine ⟨z,fun j k hj hk => Finset.card_le_one.mp hz _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩) _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)⟩

theorem wide_labels (hk : Fintype.card K=3) (t : K → Bool) (v a b c : K)
    {z : Bool} (hv : t v=z) (ha : t a=(!z)) (hb : t b=(!z)) (hc : t c=(!z))
    (hne : a≠b) : c=a ∨ c=b := by
  have hv₁ : v≠a := fun h => (Bool.not_eq_not.mpr rfl) (hv.symm.trans ((congrArg t h).trans ha))
  have hv₂ : v≠b := fun h => (Bool.not_eq_not.mpr rfl) (hv.symm.trans ((congrArg t h).trans hb))
  have hv₃ : v≠c := fun h => (Bool.not_eq_not.mpr rfl) (hv.symm.trans ((congrArg t h).trans hc))
  let g : Option Bool → K
    | none => v
    | some false => a
    | some true => b
  have hi : Function.Injective g := by
    rintro (_|(_|_)) (_|(_|_)) he
    · rfl
    · exact (hv₁ he).elim
    · exact (hv₂ he).elim
    · exact (hv₁ he.symm).elim
    · rfl
    · exact (hne he).elim
    · exact (hv₂ he.symm).elim
    · exact (hne he.symm).elim
    rfl
  obtain ⟨_|(_|_),he⟩ := ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hi,by simp [hk]⟩).surjective c
  · exact (hv₃ he).elim
  · exact Or.inl he.symm
  exact Or.inr he.symm

theorem three_columns (hk : Fintype.card K=3) (hp : priced (dialPanel f hg) A C) :
    ∃ (p : ℝ) (u : Cell G → ℝ),
      (∀ i j l,u i≠u j → u l=u i ∨ u l=u j) ∧
      (∀ i,lens p (u i) (ripple (f i.val))≤C ∧ lens p (u i) (ripple (f (boundary hg i)))≤C) := by
  obtain ⟨z,hz⟩ := narrow_label A hk
  have ht (i : Cell G) (b : Bool) : (A.owner (A.atSlot i b)).2=b :=
    congrArg Prod.snd ((hp i true rfl).2.2.2.1 b)
  let k := A.atSlot (originCell G) z
  have h₀ : (A.owner k).2=z := ht _ _
  refine ⟨A.value k,fun i => A.rate i (!z),?_,fun i => ?_⟩
  · intro i j l h
    have he : A.atSlot i (!z)≠A.atSlot j (!z) :=
      fun hv => h (congrArg A.value hv)
    exact (wide_labels hk (fun k => (A.owner k).2) k _ _ _ h₀ (ht i _) (ht j _)
      (ht l _) he).imp (congrArg A.value) (congrArg A.value)
  have hh : A.value k=A.rate i z := congrArg A.value (hz k _ h₀ (ht i z))
  rw [hh]
  have h := (hp i true rfl).2.2.2.2
  cases z
  · exact h
  rw [lens_symm,lens_symm _ _ (ripple (f (boundary hg i)))]
  exact h

end Tripod

section SingleCut

variable {J : Type} [Fintype J]
variable {f : ℝ → ℝ} {x y t σ δ : ℝ} {G : Finset ℝ} {same : Bool}
variable {L R c d C p q : ℝ}
variable {z Q : ℕ → ℝ} {I : Type} {b : I → Bool}
variable {M K U : Type} [Fintype M] [Fintype K] [Fintype U]
variable {H : Type} [Fintype H] {W : Action → Fog J H} {online : Bool} {n m : ℕ}
variable {r a h D P : ℝ} {A : Chart (Cell G) K} {hg : CutsIn G}

theorem opposite_split (hc : C<1) (hf : dial f) (hg : CutsIn G)
    {u : Cell G → ℝ} (hu : ∀ i j l,u i≠u j → u l=u i ∨ u l=u j)
    (he : ∀ i,lens p (u i) (ripple (f i.val))≤C ∧
      lens p (u i) (ripple (f (boundary hg i)))≤C) :
    ∃ x∈G,∃ q r,splitLenses p q r (ripple (f x)) C := by
  let o := originCell G
  have hl := (he o).1
  rw [show o.val=0 from rfl,hf.2.2.1,show ripple 0= -1 by norm_num [ripple]] at hl
  obtain ⟨t,ht⟩ := last_wall hg
  have hr := (he t).2
  rw [ht,hf.2.2.2,show ripple 1=1 by norm_num [ripple]] at hr
  have hs (i : Cell G) (hi : u i=u o) : boundary hg i≠1 := by
    intro h
    have ha := (he i).2
    rw [hi,h,hf.2.2.2,show ripple 1=1 by norm_num [ripple]] at ha
    unfold lens at ha hl
    linarith only [ha,hl,hc,sq_nonneg p,sq_nonneg (u o)]
  have hh : u o≠u t := fun h => hs _ h.symm ht
  let S := Finset.univ.filter (fun i : Cell G => u i=u o)
  have hS : S.Nonempty := ⟨o,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image S Subtype.val hS
  have ha := (Finset.mem_filter.mp hi).2
  have hx := (Finset.mem_insert.mp (boundary_mem hg i).1).resolve_left (hs i ha)
  let j : Cell G := ⟨_,Finset.mem_insert_of_mem hx⟩
  have hv : u j=u t := (hu o t j hh).resolve_left fun h =>
    (boundary_mem hg i).2.not_ge (hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  refine ⟨_,hx,_,_,hl,?_,?_,hr⟩
  · rw [←ha];exact (he i).2
  rw [←hv];exact (he j).1

theorem warp_domain (hf : dial f) (hx : unitPt x) : unitPt |ripple (f x)| := by
  have hh := dial_unit hf hx
  unfold ripple
  exact ⟨abs_nonneg _,abs_le.mpr ⟨by linarith only [hh.1],by linarith only [hh.2]⟩⟩

def singleKey (online : Bool) (f : ℝ → ℝ) (m : ℕ) (C : ℝ) :=
  ∃ G,CutsIn G ∧ routeDomain online G m ∧ ∃ x,Listed G x ∧ warpCost |ripple (unitLine f x)|≤C

theorem single_required (hw : linearAxis W f) (hb : Function.Surjective b)
    (hk : Fintype.card K=3) (ht : fogFits online (W ∘ axisAt b) M K U (dialPrice f C)) :
    singleKey online f (Fintype.card M) C := by
  have hf := unitLine_dial hw
  rcases lt_or_ge C 1 with hc|hc
  · obtain ⟨G,hg,hr,A,hp⟩ := dial_needed hw hb (by omega) hc.le ht
    obtain ⟨p,u,hu,he⟩ := three_columns hk hp
    obtain ⟨x,hx,q,r,h⟩ := opposite_split hc hf hg hu he
    have hv : Listed G x := Or.inr (Or.inr hx)
    exact ⟨_,hg,hr,x,hv,lenses_bound (warp_domain hf (listed_unit hg hv)) h⟩
  obtain ⟨g,_⟩ := ht
  have hp : Nonempty M := ⟨g []⟩
  refine ⟨∅,by simp [CutsIn],⟨by simp only [Finset.card_empty,Nat.zero_add];exact Fintype.card_pos (α:=M),
    fun _ => by simp [Forward]⟩,0,Or.inl rfl,?_⟩
  rw [hf.2.2.1,show |ripple 0|=1 by norm_num [ripple],single_end]
  exact hc

end SingleCut

section SingleOracle

variable {J : Type} [Fintype J]
variable {f : ℝ → ℝ} {x y t σ δ : ℝ} {G : Finset ℝ} {same : Bool}
variable {L R c d C p q : ℝ}
variable {z Q : ℕ → ℝ} {I : Type} {b : I → Bool}
variable {M K U : Type} [Fintype M] [Fintype K] [Fintype U]
variable {H : Type} [Fintype H] {W : Action → Fog J H} {online : Bool} {n m : ℕ}
variable {r a h D P : ℝ} {A : Chart (Cell G) K} {hg : CutsIn G}

theorem unit_chain (hf : dial f) (G : Finset ℝ) (hc : 1≤C) :
    cutChain f G (fun _ => 0) (fun i => i) 1 C := by
  refine ⟨by norm_num,by norm_num,fun k h => ?_,fun k h => ?_,fun k h => ?_,fun k h => ?_⟩
  · interval_cases k <;> simp [Listed]
  · interval_cases k;norm_num
  · interval_cases k;norm_num [linkPay,hf.2.2.1,lens,ripple];exact hc
  interval_cases k;norm_num [linkPay,hf.2.2.2,lens,ripple];exact hc

def singleWall (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => x
  | _ => 1

def singleSlots (p q r : ℝ) : ℕ → ℝ
  | 0 => q
  | 1 => p
  | _ => r

theorem single_chain (hf : dial f) (hg : CutsIn G) (hx : x∈G)
    (h : splitLenses p q r (ripple (f x)) C) :
    cutChain f G (singleSlots p q r) (singleWall x) 2 C := by
  refine ⟨rfl,rfl,fun k h => ?_,fun k h => ?_,fun k hh => ?_,fun k hh => ?_⟩
  · interval_cases k <;> simp [singleWall,Listed,hx]
  · interval_cases k
    · exact (hg _ hx).1
    exact (hg _ hx).2
  · interval_cases k
    · change lens q p (ripple (f 0))≤C
      rw [lens_symm,hf.2.2.1,show ripple 0= -1 by norm_num [ripple]]
      exact h.1
    exact h.2.2.1
  interval_cases k
  · exact (lens_symm q p _).trans_le h.2.1
  change lens p r (ripple (f 1))≤C
  rw [hf.2.2.2,show ripple 1=1 by norm_num [ripple]]
  exact h.2.2.2

theorem single_deploy (hw : linearAxis W f) (b : I → Bool) (hk : 3≤Fintype.card K)
    (hu : 6≤Fintype.card U) (ht : singleKey online f (Fintype.card M) C) :
    fogFits online (W ∘ axisAt b) M K U (dialPrice f C) := by
  obtain ⟨G,hg,hr,x,hx,he⟩ := ht
  have hf := unitLine_dial hw
  have hd := warp_domain hf (listed_unit hg hx)
  have hp := (warp_range hd).1.trans he
  have hh (h : 1≤C) := chain_deploy hw b hg (unit_chain hf G h) hp hr
    (by omega : 1+1≤Fintype.card K) (by omega : 2*(1+1)≤Fintype.card U)
  rcases hx with rfl|rfl|hx
  · rw [hf.2.2.1,show |ripple 0|=1 by norm_num [ripple],single_end] at he
    exact hh he
  · rw [hf.2.2.2,show |ripple 1|=1 by norm_num [ripple],single_end] at he
    exact hh he
  obtain ⟨p,q,r,h₁,h₂,h₃,h₄⟩ := warp_for_sign hd
  have hx' := single_chain hf hg hx (p:=p) (q:=q) (r:=r)
    ⟨h₁.trans he,h₂.trans he,h₃.trans he,h₄.trans he⟩
  exact chain_deploy hw b hg hx' hp hr hk hu

theorem single_oracle (hw : linearAxis W f) (hb : Function.Surjective b)
    (hk : Fintype.card K=3) (hu : 6≤Fintype.card U) :
    fogFits online (W ∘ axisAt b) M K U (dialPrice f C) ↔ singleKey online f (Fintype.card M) C :=
  ⟨single_required hw hb hk,single_deploy hw b hk.ge hu⟩

end SingleOracle

end Feedback

#print axioms Feedback.warp_square
#print axioms Feedback.warp_limits
#print axioms Feedback.warp_balance
#print axioms Feedback.warp_range
#print axioms Feedback.single_end
#print axioms Feedback.warp_zero
#print axioms Feedback.warp_split
#print axioms Feedback.split_lower
#print axioms Feedback.split_reflect
#print axioms Feedback.lenses_bound
#print axioms Feedback.warp_mono
#print axioms Feedback.warp_for_sign
#print axioms Feedback.narrow_label
#print axioms Feedback.wide_labels
#print axioms Feedback.three_columns
#print axioms Feedback.opposite_split
#print axioms Feedback.warp_domain
#print axioms Feedback.single_required
#print axioms Feedback.unit_chain
#print axioms Feedback.single_chain
#print axioms Feedback.single_deploy
#print axioms Feedback.single_oracle
