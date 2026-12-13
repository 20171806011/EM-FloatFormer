import TwoSparseTests

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section TrimTables

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

def clipFirst (a : ℝ) := max (-8) (min 8 a)

theorem clip_abs (a : ℝ) : |clipFirst a|≤8 := abs_le.mpr
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_square {d : ℝ} (hd : |d|≤1) (a : ℝ) :
    (clipFirst a-8*d)^2≤(a-8*d)^2 := by
  rcases abs_le.mp hd with ⟨hl,hu⟩
  unfold clipFirst
  by_cases ha : 8≤a
  · rw [min_eq_left ha,max_eq_right (by norm_num)]
    apply (sq_le_sq₀ (by linarith only [hu]) (by linarith only [hu,ha])).mpr
    linarith only [ha]
  rw [min_eq_right (le_of_not_ge ha)]
  rcases le_total (-8) a with h|h
  · rw [max_eq_right h]
  rw [max_eq_left h]
  linarith only [mul_nonneg (sub_nonneg.mpr h)
    (show 0≤16*d-a+8 by linarith only [h,hl])]

def clipReport (p : VectorReply J) : VectorReply J := ⟨clipFirst p.u,clipRay p.w⟩

def clipTables (T : VectorTables J M K L) : VectorTables J M K L :=
  {T with decode := fun l => clipReport (T.decode l)}

theorem report_caps (T : VectorTables J M K L) (l : L) :
    |((clipTables T).decode l).u|≤8 ∧ ‖((clipTables T).decode l).w‖≤5 :=
  ⟨clip_abs _,clip_norm _⟩

theorem report_contract (F : Fog J H) {d : ℝ} (hd : |d|≤1) (b : PanelCmd J)
    (f : Bool → VectorReply J) :
    fogLane F d b (fun y => clipReport (f y))≤fogLane F d b f := by
  refine le_trans ?_ (clip_lane F hd b f)
  rw [complete_lane,complete_lane]
  exact add_le_add (add_le_add le_rfl (fair_mono (fun y => clip_square hd (f y).u))) le_rfl

theorem clip_vector (F : Fog J H) (T : VectorTables J M K L) (m : M) :
    fogCost F (vectorRow (clipTables T) m)≤fogCost F (vectorRow T m) := by
  rw [fog_decomposition,fog_decomposition]
  exact fair_mono fun z =>
    report_contract F (field_bound _ _) _ (vectorPair T (T.hand m z))

theorem base_lipschitz (F G : Fog J H) :
    baseW F-baseW G≤18*‖fogMean F-fogMean G‖ := by
  have he := (le_abs_self _).trans (abs_norm_sub_norm_le (fogMean F) (fogMean G))
  unfold baseW
  linarith only [mul_le_mul_of_nonneg_right he
    (add_nonneg (norm_nonneg (fogMean F)) (norm_nonneg (fogMean G))),mul_le_mul_of_nonneg_right
      (add_le_add (fog_bounded F) (fog_bounded G)) (norm_nonneg (fogMean F-fogMean G))]

end TrimTables

section LipschitzCost

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

theorem lane_lipschitz (F G : Fog J H) {d : ℝ} (hd : |d|≤1) (b : PanelCmd J)
    {f : Bool → VectorReply J} (h : ∀ y,‖(f y).w‖≤5) :
    fogLane F d b f≤fogLane G d b f+48*‖fogMean F-fogMean G‖ := by
  have hi : ‖imprint b f‖≤5 := (imprint_small _ _).trans (fair_le h)
  have hg := (abs_real_inner_le_norm (fogMean F-fogMean G) (imprint b f)).trans
    (mul_le_mul_of_nonneg_left hi (norm_nonneg _))
  rw [inner_sub_left] at hg
  have he := mul_le_mul hd hg (abs_nonneg _) zero_le_one
  rw [←abs_mul,one_mul,abs_le] at he
  have hb := base_lipschitz F G
  unfold baseW at hb
  rw [fog_expanded,fog_expanded]
  linarith only [he.1,hb]

theorem clipped_lipschitz (F G : Fog J H) (T : VectorTables J M K L) (m : M) :
    fogCost F (vectorRow (clipTables T) m)≤fogCost G (vectorRow T m)+
      48*‖fogMean F-fogMean G‖ := by
  refine le_trans ?_ (add_le_add (clip_vector G T m) le_rfl)
  have he (z : Bool) :
      fogSlice F (vectorRow (clipTables T) m) z≤
        fogSlice G (vectorRow (clipTables T) m) z+48*‖fogMean F-fogMean G‖ :=
    lane_lipschitz _ _ (field_bound _ _) _ (f:=vectorPair (clipTables T) (T.hand m z))
      (fun _ => (report_caps T _).2)
  rw [fog_decomposition,fog_decomposition,fair,fair]
  linarith only [he true,he false]

end LipschitzCost

section Reachable

variable {I M : Type}
theorem shortest_distinct (P : Writer I M) {u : List I}
    (h : ∀ v : List I,v.length<u.length → P.atWord v≠P.atWord u)
    (i j : Fin (u.length+1)) (hi : i.val<j.val) :
    P.atWord (u.drop i.val)≠P.atWord (u.drop j.val) := by
  intro he
  have hl : (u.take i.val++u.drop j.val).length<u.length := by
    rw [List.length_append,List.length_take,List.length_drop]
    omega
  have hp := write_next P he (u.take i.val)
  rw [List.take_append_drop] at hp
  exact h _ hl hp.symm

theorem short_state [Fintype M] (P : Writer I M) (w : List I) :
    ∃ u : List I,u.length<Fintype.card M ∧ P.atWord u=P.atWord w := by
  classical
  have h : ∃ n,∃ u : List I,u.length=n ∧ P.atWord u=P.atWord w :=
    ⟨_,w,rfl,rfl⟩
  obtain ⟨u,hl,he⟩ := Nat.find_spec h
  have hs (v : List I) (hv : v.length<u.length) (hh : P.atWord v=P.atWord u) : False :=
    Nat.find_min h (hv.trans_eq hl) ⟨_,rfl,hh.trans he⟩
  have hi : Function.Injective (fun i : Fin (u.length+1) => P.atWord (u.drop i.val)) := by
    intro i j hj
    rcases lt_trichotomy i.val j.val with hl|hl|hl
    · exact (shortest_distinct P hs i j hl hj).elim
    · exact Fin.ext hl
    exact (shortest_distinct P hs j i hl hj.symm).elim
  have hp := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fin] at hp
  exact ⟨u,hp,he⟩

def horizon (online : Bool) (M : Type) [Fintype M] (h : ℕ) :=
  h+(if online then Fintype.card M-1 else 0)

theorem short_replay [Fintype M] {f : List I → M} (hf : writes true f)
    (w : List I) (h : ℕ) (hl : h≤w.length) :
    ∃ v,v.length≤horizon true M h ∧ f v=f w ∧
      ∃ s x y : List I,s.length=h ∧ w=s++x ∧ v=s++y := by
  obtain ⟨P,rfl⟩ := hf rfl
  obtain ⟨q,hq,he⟩ := short_state P (w.drop h)
  have hp := write_next P he (w.take h)
  rw [List.take_append_drop] at hp
  have ht : (w.take h).length=h := by rw [List.length_take,Nat.min_eq_left hl]
  refine ⟨_,?_,hp,w.take h,w.drop h,q,ht,(List.take_append_drop _ _).symm,rfl⟩
  simp only [List.length_append,ht,horizon,ite_true]
  omega

end Reachable

section RecentWriter

variable {I M : Type} [Fintype M]

def keepsRecent (p : List I → List I) (N h : ℕ) := ∀ w,(p w).length≤N ∧
  (w.length≤N → p w=w) ∧
  (p w=w ∨ ∃ s x y : List I,s.length=h ∧ w=s++x ∧ p w=s++y)

theorem terminal_project (I : Type) (h : ℕ) :
    keepsRecent (fun w : List I => w.take h) h h := by
  intro w
  have he : (w.take h).length≤h := by rw [List.length_take];exact Nat.min_le_left _ _
  refine ⟨he,fun hw => List.take_of_length_le hw,?_⟩
  rcases le_total w.length h with hw|hw
  · exact Or.inl (List.take_of_length_le hw)
  exact Or.inr ⟨w.take h,w.drop h,[],by rw [List.length_take,Nat.min_eq_left hw],
    (List.take_append_drop _ _).symm,by rw [List.append_nil]⟩

theorem online_project {f : List I → M} (hf : writes true f) (h : ℕ) :
    ∃ p : List I → List I,keepsRecent p (horizon true M h) h ∧ ∀ w,f (p w)=f w := by
  let N := horizon true M h
  have he (w : List I) : ∃ v : List I,v.length≤N ∧ (w.length≤N → v=w) ∧
      (v=w ∨ ∃ s x y : List I,s.length=h ∧ w=s++x ∧ v=s++y) ∧ f v=f w := by
    by_cases hw : w.length≤N
    · exact ⟨w,hw,fun _ => rfl,Or.inl rfl,rfl⟩
    have hh : h≤N := Nat.le_add_right _ _
    obtain ⟨v,hv,hf,hp⟩ := short_replay hf w h (hh.trans (not_le.mp hw).le)
    exact ⟨v,hv,fun hn => (hw hn).elim,Or.inr hp,hf⟩
  choose p hp hw hs hf using he
  exact ⟨p,fun w => ⟨hp w,hw w,hs w⟩,hf⟩

theorem writer_project {online : Bool} {f : List I → M} (hf : writes online f) (h : ℕ) :
    ∃ p : List I → List I,keepsRecent p (horizon online M h) h ∧
      writes online (fun w => f (p w)) := by
  cases online
  · exact ⟨_,by simpa [horizon] using terminal_project I h,fun h => by contradiction⟩
  obtain ⟨p,hp,he⟩ := online_project hf h
  exact ⟨p,hp,by rw [funext he];exact hf⟩

end RecentWriter

section WindowCost

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

def fogWindow (online : Bool) (W : List I → Fog J H) (M K L : Type)
    (N : ℕ) (E : ℝ) :=
  ∃ (f : List I → M) (T : VectorTables J M K L),writes online f ∧
    ∀ w : List I,w.length≤N → fogCost (W w) (vectorRow T (f w))≤E

def fades (W : List I → Fog J H) (h : ℕ) (δ : ℝ) :=
  ∀ s u v : List I,s.length=h →
    ‖fogMean (W (s++u))-fogMean (W (s++v))‖≤δ

variable {online : Bool} {W : List I → Fog J H} {h N : ℕ} {E δ : ℝ}

theorem sampled_necessary (hw : fogFits online W M K L E) (N : ℕ) :
    fogWindow online W M K L N E := by
  obtain ⟨f,T,hf,ht⟩ := hw
  exact ⟨f,T,hf,fun w _ => ht w⟩

theorem sample_project [Fintype M] :
    fogWindow online W M K L (horizon online M h) E ↔
      ∃ p : List I → List I,keepsRecent p (horizon online M h) h ∧
        fogFits online (fun w => W (p w)) M K L E := by
  constructor
  · rintro ⟨f,T,hf,ht⟩
    obtain ⟨p,hp,hw⟩ := writer_project hf h
    exact ⟨p,hp,_,T,hw,fun w => ht (p w) (hp w).1⟩
  rintro ⟨p,hp,f,T,hf,ht⟩
  refine ⟨f,T,hf,fun w hw => ?_⟩
  simpa only [(hp w).2.1 hw] using ht w

theorem recent_cost {p : List I → List I} (hp : keepsRecent p N h) (hd : 0≤δ)
    (hw : fades W h δ) (w : List I) :
    ‖fogMean (W w)-fogMean (W (p w))‖≤δ := by
  rcases (hp w).2.2 with he|⟨s,x,y,hs,he,hy⟩
  · rwa [he,sub_self,norm_zero]
  rw [hy,he]
  exact hw _ _ _ hs

theorem sampled_sufficient [Fintype M] (hd : 0≤δ)
    (hw : fades W h δ) (ht : fogWindow online W M K L (horizon online M h) E) :
    fogFits online W M K L (E+48*δ) := by
  obtain ⟨p,hp,f,T,hf,hc⟩ := sample_project.mp ht
  exact ⟨f,clipTables T,hf,fun w =>
    (clipped_lipschitz _ _ _ _).trans (add_le_add (hc w)
      (mul_le_mul_of_nonneg_left (recent_cost hp hd hw w) (by norm_num)))⟩

end WindowCost

section CutWords

abbrev CutWord (I : Type) (N : ℕ) := {w : List I // w.length≤N}

variable {I M : Type} {N : ℕ}

def wordPad (q : CutWord I N) (i : Fin N) := q.val[i.val]?

theorem pad_injective (I : Type) (N : ℕ) : Function.Injective (wordPad (I:=I) (N:=N)) := by
  intro u v he
  apply Subtype.ext
  apply List.ext_getElem?
  intro i
  rcases lt_or_ge i N with h|h
  · exact congrFun he ⟨i,h⟩
  rw [List.getElem?_eq_none (u.property.trans h),List.getElem?_eq_none (v.property.trans h)]

abbrev cutFinite (I : Type) [Fintype I] (N : ℕ) : Fintype (CutWord I N) :=
  Fintype.ofInjective wordPad (pad_injective I N)

def firstCut (I : Type) (N : ℕ) : CutWord I N := ⟨[],Nat.zero_le _⟩

def addCut (a : I) (u : CutWord I N) (hu : u.val.length<N) : CutWord I N :=
  ⟨a::u.val,hu⟩

def consistentCut (online : Bool) (f : CutWord I N → M) :=
  online=true → ∀ u v : CutWord I N,∀ a : I,∀ hu hv,
    f u=f v → f (addCut a u hu)=f (addCut a v hv)

theorem cut_required {online : Bool} {f : List I → M} (hf : writes online f) (N : ℕ) :
    consistentCut online (fun w : CutWord I N => f w.val) := by
  intro ho u v a hu hv he
  obtain ⟨P,rfl⟩ := hf ho
  exact congrArg (fun m => P.move m a) he

theorem cut_transition {f : CutWord I N → M} (h : consistentCut true f) (m : M) (a : I) :
    ∃ m',∀ u : CutWord I N,∀ hu : u.val.length<N,f u=m → f (addCut a u hu)=m' := by
  by_cases he : ∃ v : CutWord I N,v.val.length<N ∧ f v=m
  · obtain ⟨v,hv,hg⟩ := he
    exact ⟨f (addCut a v hv),fun u hu hh => h rfl u v a hu hv (hh.trans hg.symm)⟩
  exact ⟨m,fun u hu hh => (he ⟨u,hu,hh⟩).elim⟩

theorem cut_writer {f : CutWord I N → M} (h : consistentCut true f) :
    ∃ P : Writer I M,∀ u : CutWord I N,P.atWord u.val=f u := by
  choose move hm using cut_transition h
  let P : Writer I M := ⟨f (firstCut I N),move⟩
  refine ⟨P,?_⟩
  rintro ⟨w,hw⟩
  change P.atWord w=f ⟨w,hw⟩
  induction w with
  | nil => rfl
  | cons a w ih =>
    have hu : w.length<N := hw
    rw [Writer.atWord,ih hu.le]
    exact (hm _ a ⟨w,hu.le⟩ hu rfl).symm

theorem cut_extend {online : Bool} {f : CutWord I N → M} (h : consistentCut online f) :
    ∃ g : List I → M,writes online g ∧ ∀ u : CutWord I N,g u.val=f u := by
  cases online
  · refine ⟨fun w => if hw : w.length≤N then f ⟨w,hw⟩ else f (firstCut I N),
      fun he => by contradiction,fun u => ?_⟩
    simp [u.property]
  obtain ⟨P,hp⟩ := cut_writer h
  exact ⟨P.atWord,fun _ => ⟨P,rfl⟩,hp⟩

end CutWords

section CutPrices

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable [Fintype K] [Fintype L]

def cutPrices (online : Bool) (W : List I → Fog J H) (M K L : Type)
    [Fintype K] [Fintype L] (N : ℕ) (E : ℝ) :=
  ∃ (f : CutWord I N → M) (D : Wiring M K L),consistentCut online f ∧
    (∀ u,keyed D (f u)) ∧ fogPrices D f (fun u => W u.val) E

def shortPrices (online : Bool) (W : List I → Fog J H) (M K : Type)
    [Fintype K] (N : ℕ) (E : ℝ) :=
  ∃ (f : CutWord I N → M) (j : M → K) (k : K),consistentCut online f ∧
    (∀ u,j (f u)≠k) ∧ halfPrices j f (fun u => W u.val) E

theorem window_prices (online : Bool) (W : List I → Fog J H) (M : Type)
    (hk : 2≤Fintype.card K) (hl : 4≤Fintype.card L) (N : ℕ) (E : ℝ) :
    fogWindow online W M K L N E ↔ cutPrices online W M K L N E := by
  constructor
  · rintro ⟨f,T,hf,ht⟩
    let g (u : CutWord I N) := f u.val
    obtain ⟨D,X,hd,hx,_,hc⟩ := public_extract (fun u : CutWord I N => W u.val) g
      (Classical.choice (pair_embed hk)) (Classical.choice (four_embed hl))
      (T:=T) (fun u => ht _ u.property)
    exact ⟨g,D,cut_required hf N,hd,fog_cone_prices hx hc⟩
  rintro ⟨f,D,hf,hd,hp⟩
  obtain ⟨g,hg,he⟩ := cut_extend hf
  obtain ⟨X,hx,hc⟩ := fog_from_prices hp
  refine ⟨g,coneTables hx.1,hg,fun w hw => ?_⟩
  let u : CutWord I N := ⟨w,hw⟩
  change fogCost (W u.val) (vectorRow _ (g u.val))≤_
  rw [he]
  exact (fog_slack hx.1 _ (hd u)).trans (hc u)

theorem short_priced_upper {online : Bool} {W : List I → Fog J H} {N : ℕ} {E : ℝ}
    (hl : 3≤Fintype.card L) (h : shortPrices online W M K N E) :
    fogWindow online W M K L N E := by
  obtain ⟨f,j,k,hf,hj,hp⟩ := h
  obtain ⟨g,hg,he⟩ := cut_extend hf
  obtain ⟨X,hx,hc⟩ := half_adequate hp
  obtain ⟨q⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Option Bool)≤Fintype.card L by simpa using hl)
  refine ⟨g,shortTables hx.1 k q,hg,fun w hw => ?_⟩
  let u : CutWord I N := ⟨w,hw⟩
  change fogCost (W u.val) (vectorRow _ (g u.val))≤_
  rw [he]
  exact (short_fog hx.1 q (hj u) _).trans (hc u)

theorem window_three_prices (online : Bool) (W : List I → Fog J H) (M : Type)
    [Fintype M] (hk : 2≤Fintype.card K) (hl : Fintype.card L=3) (h : ℕ) (E : ℝ) :
    fogWindow online W M K L (horizon online M h) E ↔
      shortPrices online W M K (horizon online M h) E := by
  refine ⟨?_,short_priced_upper hl.ge⟩
  intro ht
  obtain ⟨p,hp,hh⟩ := sample_project.mp ht
  obtain ⟨f,j,k,q,v,hf,hj,hq,hv,hc⟩ := half_necessary hk hl.le hh
  refine ⟨_,j,k,cut_required hf _,fun u => hj u.val,half_required hq hv (fun u => ?_)⟩
  simpa only [(hp u.val).2.1 u.property] using hc u.val

end CutPrices

end Feedback

#print axioms Feedback.clip_abs
#print axioms Feedback.clip_square
#print axioms Feedback.report_caps
#print axioms Feedback.report_contract
#print axioms Feedback.clip_vector
#print axioms Feedback.base_lipschitz
#print axioms Feedback.lane_lipschitz
#print axioms Feedback.clipped_lipschitz
#print axioms Feedback.shortest_distinct
#print axioms Feedback.short_state
#print axioms Feedback.short_replay
#print axioms Feedback.terminal_project
#print axioms Feedback.online_project
#print axioms Feedback.writer_project
#print axioms Feedback.sampled_necessary
#print axioms Feedback.sample_project
#print axioms Feedback.recent_cost
#print axioms Feedback.sampled_sufficient
#print axioms Feedback.pad_injective
#print axioms Feedback.cut_required
#print axioms Feedback.cut_transition
#print axioms Feedback.cut_writer
#print axioms Feedback.cut_extend
#print axioms Feedback.window_prices
#print axioms Feedback.short_priced_upper
#print axioms Feedback.window_three_prices
