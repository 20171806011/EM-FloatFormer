import TwoDigitalPanels
import TwoReliability
import TwoPole

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section Fitted

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {S : Type} [Fintype S] [Nonempty S] [Fintype K] [Fintype L]
variable {D : Wiring M K L} {u : S → M} {F : S → Fog J H} {E : ℝ}
    {j : M → K} {a : K}

theorem bulk_required (k : ℕ) (h : fogPrices D u F E) :
    bidBound (fogGame D u F) k≤E := by
  obtain ⟨X,hx,hc⟩ := fog_from_prices h
  exact (solve_surface (fogGame D u F) k).2.2 X hx E hc

theorem half_required_bid (k : ℕ) (h : halfPrices j u F E) :
    bidBound (halfGame j u F) k≤E := by
  obtain ⟨X,hx,hc⟩ := half_adequate h
  exact (solve_surface (halfGame j u F) k).2.2 X hx E hc

theorem bulk_issue (k : ℕ) (hd : ∀ i,keyed D (u i)) (h : bidBound (fogGame D u F) k≤E) :
    ∃ T : VectorTables J M K L,cleanTables T ∧
      ∀ i,fogCost (F i) (vectorRow T (u i))≤E+320*pix k := by
  obtain ⟨hx,hb,_⟩ := solve_surface (fogGame D u F) k
  change issued (fogGame D u F) k∈pocket J D at hx
  exact ⟨coneTables hx.1,clean_cone hx,fun i => (fog_slack hx.1 _ (hd i)).trans
    ((hb i).trans (add_le_add h le_rfl))⟩

theorem half_issue (k : ℕ) (hl : 3≤Fintype.card L) (hd : ∀ i,j (u i)≠a)
    (h : bidBound (halfGame j u F) k≤E) :
    ∃ T : VectorTables J M K L,cleanTables T ∧
      ∀ i,fogCost (F i) (vectorRow T (u i))≤E+320*pix k := by
  obtain ⟨hx,hb,_⟩ := solve_surface (halfGame j u F) k
  change issued (halfGame j u F) k∈pocket J (oneWire j) at hx
  obtain ⟨q⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Option Bool)≤Fintype.card L by simpa using hl)
  exact ⟨shortTables hx.1 a q,clean_short hx a q,fun i => (short_fog hx.1 q (hd i) _).trans
    ((hb i).trans (add_le_add h le_rfl))⟩

end Fitted

section SmallFit

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

theorem zero_clean (J : Type) [Fintype J] : cleanTables (keepZero J) := by
  refine ⟨fun _ => rfl,fun _ => zero_le_one,fun _ => ⟨⟨none,rfl⟩,?_,?_⟩⟩
  · apply PiLp.ext
    rintro (_|i) <;> rfl
  change |(0:ℝ)|≤5
  norm_num

theorem y_clean (J : Type) [Fintype J] : cleanTables (keepY J) := by
  refine ⟨fun _ => rfl,fun _ => zero_le_one,fun y => ⟨⟨none,rfl⟩,rfl,?_⟩⟩
  change |sg y*4|≤5
  rw [abs_mul,sg_abs]
  norm_num

theorem u_clean (J : Type) [Fintype J] : cleanTables (keepU J) := by
  refine ⟨fun _ => rfl,fun _ => zero_le_one,fun z => ⟨⟨some z,rfl⟩,?_,?_⟩⟩
  · apply PiLp.ext
    rintro (_|i) <;> rfl
  change |(0:ℝ)|≤5
  norm_num

def cleanCut (online : Bool) (W : List I → Fog J H) (M K L : Type) (N : ℕ) (E : ℝ) :=
  ∃ (f : CutWord I N → M) (T : VectorTables J M K L),consistentCut online f ∧
    cleanTables T ∧ ∀ u,fogCost (W u.val) (vectorRow T (f u))≤E

variable {online : Bool} {W : List I → Fog J H} {M' K' L' : Type}
    {E : ℝ} {N : ℕ}

theorem passed_clean [Nonempty M'] [Nonempty K'] [Nonempty L']
    (i : M' ↪ M) (j : K' ↪ K) (l : L' ↪ L)
    {T : VectorTables J M' K' L'} (h : cleanTables T) : cleanTables (passTables i j l T) :=
  ⟨fun _ => h.1 _,fun _ => h.2.1 _,fun _ => h.2.2 _⟩

theorem small_clean [Nonempty M] [Nonempty K'] [Nonempty L']
    (j : K' ↪ K) (l : L' ↪ L) {T : VectorTables J Unit K' L'}
    (hc : cleanTables T) (h : ∀ u : CutWord I N,fogCost (W u.val) (vectorRow T ())≤E)
    (k : ℕ) :
    cleanCut online W M K L N (E+320*pix k) := by
  refine ⟨fun _ => oneEmb M (),passTables (oneEmb M) j l T,
    fun _ _ _ _ _ _ _ => rfl,passed_clean _ _ _ hc,fun u => ?_⟩
  rw [pass_row]
  exact (h u).trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (pix_pos k).le))

end SmallFit

section Trained

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable [Fintype I]

def trainedCut (online : Bool) (W : List I → Fog J H) (M K L : Type)
    [Fintype K] [Fintype L] (N k : ℕ) (E : ℝ) :=
  let _ := cutFinite I N
  if Fintype.card L=1 then ∀ w : CutWord I N,64+baseW (W w.val)≤E
  else if Fintype.card K=1 then ∀ w : CutWord I N,48+baseW (W w.val)≤E
  else if Fintype.card L=2 then ∀ w : CutWord I N,baseW (W w.val)≤E
  else if Fintype.card L=3 then
    ∃ (f : CutWord I N → M) (j : M → K) (a : K),consistentCut online f ∧
      (∀ u,j (f u)≠a) ∧ bidBound (halfGame j f (fun w => W w.val)) k≤E
  else
    ∃ (f : CutWord I N → M) (D : Wiring M K L),consistentCut online f ∧
      (∀ u,keyed D (f u)) ∧ bidBound (fogGame D f (fun w => W w.val)) k≤E

variable [Fintype M] [Fintype K] [Fintype L]
variable {online : Bool} {W : List I → Fog J H} {E : ℝ} {k n : ℕ}

theorem trained_required (k : ℕ) (h : fogWindow online W M K L (horizon online M n) E) :
    trainedCut online W M K L (horizon online M n) k E := by
  have hh := h
  obtain ⟨f,T,_,ht⟩ := hh
  have hk : 0<Fintype.card K := Fintype.card_pos_iff.mpr ⟨T.hand (f []) true⟩
  have hl : 0<Fintype.card L := Fintype.card_pos_iff.mpr ⟨T.save (T.hand (f []) true) true⟩
  let _ := cutFinite I (horizon online M n)
  let _ : Nonempty (CutWord I (horizon online M n)) := ⟨firstCut _ _⟩
  dsimp only [trainedCut]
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
    exact ⟨g,j,a,hg,hj,half_required_bid k hp⟩
  obtain ⟨g,D,hg,hd,hp⟩ :=
    (window_prices online W M (K:=K) (L:=L) (by omega) (by omega) _ E).mp h
  exact ⟨g,D,hg,hd,bulk_required k hp⟩


variable [Nonempty M] [Nonempty K] [Nonempty L]

omit [Fintype M] in
theorem train_outputs {N : ℕ} (h : trainedCut online W M K L N k E) :
    cleanCut online W M K L N (E+320*pix k) := by
  let _ := cutFinite I N
  let _ : Nonempty (CutWord I N) := ⟨firstCut _ _⟩
  have hk : 0<Fintype.card K := Fintype.card_pos
  have hl : 0<Fintype.card L := Fintype.card_pos
  dsimp only [trainedCut] at h
  split at h
  · exact small_clean (oneEmb K) (oneEmb L) (zero_clean _)
      (fun u => (keep_zero_cost _).trans_le (h u)) k
  split at h
  · exact small_clean (oneEmb K) (Classical.choice (pair_embed (by omega))) (y_clean _)
      (fun u => (keep_y_cost _).trans_le (h u)) k
  split at h
  · exact small_clean (Classical.choice (pair_embed (by omega)))
      (Classical.choice (pair_embed (by omega))) (u_clean _)
      (fun u => (keep_u_formula _ (fun _ => staticPanel J)).trans_le (h u)) k
  split at h
  next he =>
    obtain ⟨f,j,a,hf,hj,hp⟩ := h
    obtain ⟨T,hc,ht⟩ := half_issue k he.ge hj hp
    exact ⟨f,T,hf,hc,ht⟩
  obtain ⟨f,D,hf,hd,hp⟩ := h
  obtain ⟨T,hc,ht⟩ := bulk_issue k hd hp
  exact ⟨f,T,hf,hc,ht⟩

end Trained

section Synthesis

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable [Fintype I] [Fintype M] [Fintype K] [Fintype L]
variable [Nonempty M] [Nonempty K] [Nonempty L]
variable {online : Bool} {W : List I → Fog J H} {E δ : ℝ} {k n : ℕ}

theorem synthesize (hd : 0≤δ) (hw : fades W n δ)
    (h : trainedCut online W M K L (horizon online M n) k E) :
    codedAt online W M K L k (E+48*δ+440*pix k) := by
  obtain ⟨f,T,hf,ht,hc⟩ := train_outputs h
  rw [show E+48*δ+440*pix k=E+320*pix k+48*δ+120*pix k by ring]
  exact issue_cut k hd hw hf ht hc

theorem trained_bounds (hd : 0≤δ) (hw : fades W n δ) (k : ℕ) :
    (optimalExtra online W M K L≤E →
      trainedCut online W M K L (horizon online M n) k E) ∧
    (trainedCut online W M K L (horizon online M n) k E →
      optimalExtra online W M K L≤E+48*δ+440*pix k) :=
  ⟨fun h => trained_required k (sampled_necessary (best_budget.mpr h) _),
    fun h => floor_value (code_suffices (synthesize hd hw h))⟩

omit [Fintype M] in
theorem trained_window {N : ℕ} (h : trainedCut online W M K L N k E) :
    fogWindow online W M K L N (E+320*pix k) := by
  obtain ⟨f,T,hf,_,ht⟩ := train_outputs h
  obtain ⟨g,hg,he⟩ := cut_extend hf
  refine ⟨g,T,hg,fun w hw => ?_⟩
  have hh : g w=f ⟨w,hw⟩ := he ⟨w,hw⟩
  rw [hh]
  exact ht ⟨w,hw⟩

theorem all_training :
    optimalExtra online W M K L≤E ↔
    ∀ n,trainedCut online W M K L (horizon online M n) n E := by
  rw [←best_budget]
  refine ⟨fun h n => trained_required n (sampled_necessary h _),?_⟩
  intro h
  apply (window_complete _ _ _ _ _ _).mpr
  intro n
  have he : E+320*pix (n+9)≤E+pix n := by
    have hx := pix_shift 9 n
    rw [add_comm 9] at hx
    norm_num at hx
    linarith only [hx,pix_pos (n+9)]
  obtain ⟨f,T,hf,ht⟩ := raise_window (trained_window (h (n+9))) he
  exact ⟨f,T,hf,fun w hw => ht w (hw.trans (Nat.add_le_add_right (Nat.le_add_right _ _) _))⟩

theorem trained_refutation :
    E<optimalExtra online W M K L ↔
      ∃ n,¬trainedCut online W M K L (horizon online M n) n E := by
  rw [←not_le,all_training,not_forall]

end Synthesis

section GlobalRound

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

def cleanFit (online : Bool) (W : List I → Fog J H) (M K L : Type) (E : ℝ) :=
  ∃ (g : List I → M) (T : VectorTables J M K L),writes online g ∧ cleanTables T ∧
    ∀ w,fogCost (W w) (vectorRow T (g w))≤E

variable {online : Bool} {W : List I → Fog J H} {E : ℝ}

theorem clean_once [Nonempty M] {A B : Type} [Nonempty A] [Nonempty B]
    (j : A ↪ K) (l : B ↪ L) {T : VectorTables J Unit A B} (hc : cleanTables T)
    (h : ∀ w,fogCost (W w) (vectorRow T ())≤E) :
    cleanFit online W M K L E :=
  ⟨_,passTables (oneEmb M) j l T,one_name I M online (oneEmb M ()),passed_clean _ _ _ hc,
    fun w => by rw [pass_row];exact h w⟩

variable [Fintype K] [Fintype L]

theorem clean_available (h : fogFits online W M K L E) :
    cleanFit online W M K L E := by
  have h' := h
  obtain ⟨f,T,_,ht⟩ := h'
  let _ : Nonempty M := ⟨f []⟩
  let _ : Nonempty K := ⟨T.hand (f []) true⟩
  let _ : Nonempty L := ⟨T.save (T.hand (f []) true) true⟩
  have hm : 0<Fintype.card K := Fintype.card_pos
  have hn : 0<Fintype.card L := Fintype.card_pos
  by_cases hl : Fintype.card L=1
  · let _ := card_one_type L hl
    exact clean_once (oneEmb K) (oneEmb L) (zero_clean _)
      (fun w => (keep_zero_cost _).trans_le ((keep_none_lower _ T _).trans (ht w)))
  by_cases hk : Fintype.card K=1
  · let _ := card_one_type K hk
    exact clean_once (oneEmb K) (Classical.choice (pair_embed (by omega))) (y_clean _)
      (fun w => (keep_y_cost _).trans_le ((keep_y_lower _ T _).trans (ht w)))
  by_cases hg : Fintype.card L=2
  · exact clean_once (Classical.choice (pair_embed (by omega)))
      (Classical.choice (pair_embed hg.ge)) (u_clean _)
      (fun w => (keep_u_formula _ (fun _ => staticPanel J)).trans_le
        ((keep_u_lower hg.le _ _ _).trans (ht w)))
  by_cases ht : Fintype.card L=3
  · obtain ⟨g,j,a,hg,hj,hp⟩ :=
      (public_three_prices online W M (K:=K) (by omega) ht E).mp h
    obtain ⟨X,hx,hc⟩ := half_adequate hp
    obtain ⟨q⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Option Bool)≤Fintype.card L by simp [ht])
    exact ⟨g,shortTables hx.1 a q,hg,clean_short hx _ _,fun w =>
      (short_fog hx.1 q (hj w) _).trans (hc w)⟩
  obtain ⟨g,D,hg,hd,hp⟩ :=
    (public_all_prices online W M (K:=K) (L:=L) (by omega) (by omega) E).mp h
  obtain ⟨X,hx,hc⟩ := fog_from_prices hp
  exact ⟨g,coneTables hx.1,hg,clean_cone hx,fun w => (fog_slack hx.1 _ (hd w)).trans (hc w)⟩

theorem global_round (k : ℕ) (h : fogFits online W M K L E) :
    codedAt online W M K L k (E+120*pix k) := by
  obtain ⟨f,T,hf,hd,hh⟩ := clean_available h
  obtain ⟨P,hp,he⟩ := to_digits k hd
  exact ⟨f,P,hf,hp,fun w => by
    rw [he]
    exact (snapped_fog _ _ hd _).trans (add_le_add (hh w) le_rfl)⟩

end GlobalRound

section BankFade

variable {d r k : ℕ} {online : Bool} {g : Fin d → Action}

theorem bank_tight {u : Plane (Fin d)} {C : ℝ}
    (h : ∀ j,|u j|≤C/(d+1:ℝ)) : 4*‖u‖^2≤C^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ 4*∑ _ : Fin d,(C/(d+1:ℝ))^2 := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => sq_le_sq.mpr ((h j).trans (le_abs_self _))) (by norm_num)
    _ ≤ C^2 := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,div_pow,
        ←mul_div_assoc,←mul_div_assoc,div_le_iff₀ (by positivity),←mul_assoc,mul_comm _ (C^2)]
      exact mul_le_mul_of_nonneg_left
        (by linarith only [sq_nonneg ((d:ℝ)-1)]) (sq_nonneg _)

theorem unit_sep (x y : Action) : |x.val-y.val|≤1 :=
  abs_le.mpr ⟨by linarith only [x.property.1,y.property.2],
    by linarith only [x.property.2,y.property.1]⟩

theorem rate_lag (u v s : List (BankBits d r)) :
    |(bankAt (s++u)).rate.val-(bankAt (s++v)).rate.val|≤pix s.length := by
  induction s with
  | nil => simpa [pix] using unit_sep (bankAt u).rate (bankAt v).rate
  | cons a s ih =>
    simp only [List.length_cons,List.cons_append,bankAt,bankUpdate,pushDigit,step_shrink,
      show pix (s.length+1)=pix s.length/2 by unfold pix;rw [pow_succ];ring]
    exact div_le_div_of_nonneg_right ih (by norm_num)

theorem bank_fades (g : Fin d → Action) (s u v : List (BankBits d r)) :
    ‖(bankWorld g r (s++u)).v-(bankWorld g r (s++v)).v‖^2≤pix s.length^2 := by
  refine (chart_upper _ _).trans (bank_tight fun j => ?_)
  rw [map_delta]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [bankVisible,bankVisible,bank_lag]
  exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (pix_pos _).le)
    (g j).property.2).trans (mul_le_of_le_one_left (pix_pos _).le (unit_sep _ _))

theorem rate_tight (x y : Action) :
    |reliability x-reliability y|≤2/5*|x.val-y.val| := by
  have hx : 0≤rateParam x := by linarith only [rate_param x]
  have hy : 0≤rateParam y := by linarith only [rate_param y]
  have hg := mul_le_mul (rate_param x).2 (rate_param y).2 hy (by norm_num)
  have hp := rate_den_pos x
  have hq := rate_den_pos y
  rw [rate_difference,abs_mul,mul_comm (2/5:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  linarith only [(rate_product x y).1,hg]

theorem star_fades (g : Fin d → Action) (r n : ℕ) :
    fades (starWorld g r) n (pix n) := by
  rintro s u v rfl
  let x := (bankAt (s++u)).rate
  let y := (bankAt (s++v)).rate
  have he (z : Action) : reliability z≤9/10 := by
    have h := rate_den_pos z
    rw [reliability,div_le_iff₀ (by positivity)]
    linarith only [rate_param z,rate_den z]
  rw [starWorld,starWorld,rate_mean,rate_mean,←sq_le_sq₀ (norm_nonneg _) (pix_pos _).le,star_metric]
  have ha := (rate_tight x y).trans (mul_le_mul_of_nonneg_left (rate_lag u v s) (by norm_num))
  have hb := mul_le_mul (he x) (he y) (reliability_pos y).le (by norm_num)
  have hc := mul_le_mul hb (bank_fades g s u v) (sq_nonneg _) (by norm_num)
  rw [←sq_le_sq₀ (abs_nonneg _) (by have := pix_pos s.length;positivity),sq_abs] at ha
  linarith only [ha,hc,sq_nonneg (pix s.length)]

end BankFade

section PlainWorld

variable {J : Type} [Fintype J]
variable {I M K L : Type}

def seen (t : Facing J) : Fog J Unit :=
  ⟨fun _ => 1,by exact ⟨fun _ => le_rfl.trans zero_le_one,by simp⟩,fun _ => t⟩

theorem seen_mean (t : Facing J) : fogMean (seen t)=t.v := by
  simp [seen,fogMean]

theorem seen_row (t : Facing J) (T : VectorTest J) :
    fogCost (seen t) T=bladeCost t T := by
  rw [fog_cost_formula,fogOffset,seen_mean,t.norm]
  simp [seen,fogAvg]

theorem seen_budgets (online : Bool) (W : List I → Facing J) (M K L : Type) (E : ℝ) :
    fogFits online (seen ∘ W) M K L E ↔ bladeFits online W M K L E := by
  simp only [fogFits,bladeFits,Function.comp_apply,seen_row]

theorem seen_fades {d : ℕ} (g : Fin d → Action) (r n : ℕ) :
    fades (seen ∘ bankWorld g r) n (pix n) := by
  rintro s u v rfl
  simp only [Function.comp_apply,seen_mean]
  exact (sq_le_sq₀ (norm_nonneg _) (pix_pos _).le).mp (bank_fades g s u v)

theorem bands_lag (s u v : List BandLetter) :
    |bandAt (s++u)-bandAt (s++v)|≤2/(8:ℝ)^s.length := by
  induction s with
  | nil =>
    simp only [List.nil_append,List.length_nil,pow_zero,div_one]
    exact abs_le.mpr ⟨by linarith only [(band_bound u).1,(band_bound v).2],
      by linarith only [(band_bound u).2,(band_bound v).1]⟩
  | cons a s ih =>
    simp only [List.cons_append,List.length_cons,bandAt,pow_succ,←div_div]
    exact (band_shrink _ _ _).trans (div_le_div_of_nonneg_right ih (by norm_num))

theorem bands_fade (n : ℕ) : fades (seen ∘ bands) n (1/(2*8^n:ℝ)) := by
  rintro s u v rfl
  simp only [Function.comp_apply,seen_mean,bands]
  rw [←sq_le_sq₀ (norm_nonneg _) (by positivity),arcPole_chord]
  set x := bandAt (s++u)
  set y := bandAt (s++v)
  have ha : 64*64≤(64+x^2)*(64+y^2) :=
    mul_le_mul (by linarith only [sq_nonneg x]) (by linarith only [sq_nonneg y])
      (by norm_num) (by positivity)
  have hb := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (bands_lag s u v)
  rw [sq_abs] at hb
  apply (div_le_div_of_nonneg_left (by positivity) (by norm_num) ha).trans
  rw [show (1/(2*8^s.length:ℝ))^2=256*(2/(8:ℝ)^s.length)^2/(64*64) by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) (by norm_num)

end PlainWorld

end Feedback

#print axioms Feedback.bulk_required
#print axioms Feedback.half_required_bid
#print axioms Feedback.bulk_issue
#print axioms Feedback.half_issue
#print axioms Feedback.zero_clean
#print axioms Feedback.y_clean
#print axioms Feedback.u_clean
#print axioms Feedback.passed_clean
#print axioms Feedback.small_clean
#print axioms Feedback.trained_required
#print axioms Feedback.train_outputs
#print axioms Feedback.synthesize
#print axioms Feedback.trained_bounds
#print axioms Feedback.trained_window
#print axioms Feedback.all_training
#print axioms Feedback.trained_refutation
#print axioms Feedback.clean_once
#print axioms Feedback.clean_available
#print axioms Feedback.global_round
#print axioms Feedback.bank_tight
#print axioms Feedback.unit_sep
#print axioms Feedback.rate_lag
#print axioms Feedback.bank_fades
#print axioms Feedback.rate_tight
#print axioms Feedback.star_fades
#print axioms Feedback.seen_mean
#print axioms Feedback.seen_row
#print axioms Feedback.seen_budgets
#print axioms Feedback.seen_fades
#print axioms Feedback.bands_lag
#print axioms Feedback.bands_fade
