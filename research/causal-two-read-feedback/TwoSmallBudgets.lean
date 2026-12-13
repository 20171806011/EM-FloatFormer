import TwoLivePairs

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section LargerTables

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {A B C : Type}

def passNames [Nonempty M] (i : M ↪ A) (P : Writer I M) : Writer I A where
  start := i P.start
  move m a := i (P.move (Function.invFun i m) a)

theorem pass_exact [Nonempty M] (i : M ↪ A) (P : Writer I M) (w : List I) :
    (passNames i P).atWord w=i (P.atWord w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [Writer.atWord,Writer.atWord,ih]
    change i (P.move (Function.invFun i (i (P.atWord w))) a)=_
    rw [Function.leftInverse_invFun i.injective]

theorem pass_writes [Nonempty M] (i : M ↪ A) {f : List I → M} {online : Bool}
    (hf : writes online f) : writes online (fun w => i (f w)) := by
  intro hon
  obtain ⟨P,rfl⟩ := hf hon
  exact ⟨passNames i P,funext (pass_exact i P)⟩

variable [Nonempty M] [Nonempty K] [Nonempty L]

def passTables (i : M ↪ A) (j : K ↪ B) (k : L ↪ C) (T : VectorTables J M K L) :
    VectorTables J A B C where
  first m := T.first (Function.invFun i m)
  hand m z := j (T.hand (Function.invFun i m) z)
  second b := T.second (Function.invFun j b)
  save b y := k (T.save (Function.invFun j b) y)
  decode l := T.decode (Function.invFun k l)

theorem pass_row (i : M ↪ A) (j : K ↪ B) (k : L ↪ C) (T : VectorTables J M K L) (m : M) :
    vectorRow (passTables i j k T) (i m)=vectorRow T m := by
  have hi (x : M) : Function.invFun i (i x)=x := Function.leftInverse_invFun i.injective x
  have hj (x : K) : Function.invFun j (j x)=x := Function.leftInverse_invFun j.injective x
  have hk (x : L) : Function.invFun k (k x)=x := Function.leftInverse_invFun k.injective x
  unfold vectorRow vectorPair
  simp only [passTables,hi,hj,hk]

theorem fog_extend (i : M ↪ A) (j : K ↪ B) (k : L ↪ C) {online : Bool}
    {W : List I → Fog J H} {E : ℝ} (h : fogFits online W M K L E) :
    fogFits online W A B C E := by
  obtain ⟨f,T,hf,ht⟩ := h
  exact ⟨fun w => i (f w),passTables i j k T,pass_writes i hf,fun w => by rw [pass_row];exact ht w⟩

theorem one_name (I M : Type) (online : Bool) (m : M) :
    writes online (fun _ : List I => m) := by
  intro _
  let P : Writer I M := ⟨m,fun _ _ => m⟩
  exact ⟨P,funext fun w => by cases w <;> rfl⟩

end LargerTables

section FewLabels

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

theorem keep_none_formula (F : Fog J H) (a : Direction) (b : Bool → PanelCmd J)
    (p : VectorReply J) :
    fogCost F ⟨a,b,fun _ _ => p⟩=64+baseW F+p.u^2+‖p.w‖^2 := by
  rw [fog_decomposition]
  have hh (z : Bool) := loop_part F (sg z*a.x) (b z) (f:=fun _ => p) rfl
  simp only [fogSlice,complete_lane,hh,UError,fair]
  simp only [show sg true=1 from rfl,show sg false= -1 from rfl]
  ring

theorem keep_none_lower [Subsingleton L] (F : Fog J H)
    (D : VectorTables J M K L) (m : M) :
    64+baseW F≤fogCost F (vectorRow D m) := by
  let l := D.save (D.hand m true) true
  have he : (fun z => vectorPair D (D.hand m z))=(fun _ _ => D.decode l) := by
    funext z y
    exact congrArg D.decode (Subsingleton.elim _ _)
  rw [vectorRow,he,keep_none_formula]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)

theorem keep_y_formula (F : Fog J H) (a : Direction) (b : PanelCmd J)
    (f : Bool → VectorReply J) :
    fogCost F (fixedVector a b (fun _ => f))=
      64+baseW F+fair (fun y => (f y).u^2)+radialMean (widths f)^2+radialSpread (widths f)
        -8*b.c*bladePrint f none := by
  simp only [fog_decomposition,fogSlice,fixedVector,fog_expanded,UError,fair,baseW,
    show sg true=1 from rfl,show sg false= -1 from rfl]
  ring

theorem keep_y_lower [Subsingleton K] (F : Fog J H) (D : VectorTables J M K L) (m : M) :
    48+baseW F≤fogCost F (vectorRow D m) := by
  let k := D.hand m true
  let f := vectorPair D k
  have he : (fun z => D.hand m z)=fun _ => k := by funext _; exact Subsingleton.elim _ _
  have hu : vectorRow D m=fixedVector (D.first m) (D.second k) (fun _ => f) := by
    have hh (z : Bool) : D.hand m z=k := congrFun he z
    simp only [vectorRow,hh,fixedVector,f]
  rw [hu,keep_y_formula]
  linarith only [anchor_covers (D.second k) f,anchor_sum (D.second k) f,
    show 0≤fair (fun y => (f y).u^2) from le_fair fun _ => sq_nonneg _,
    show 0≤radialSpread (widths f) from sq_nonneg _,sq_nonneg (anchorAmp (D.second k) f-4),
    sq_nonneg ‖imprint (D.second k) f‖]

theorem keep_u_formula (F : Fog J H) (b : Bool → PanelCmd J) :
    fogCost F ⟨axis,b,fun z _ => ⟨8*sg z,0⟩⟩=baseW F := by
  rw [fog_decomposition]
  have ht (z : Bool) : fogSlice F ⟨axis,b,fun r _ => ⟨8*sg r,0⟩⟩ z=baseW F := by
    rw [fogSlice,complete_lane,loop_part _ _ _ (by rfl)]
    simp [axis,UError,fair,sg_sq]
  exact (congrArg fair (funext ht)).trans (fair_const _)

end FewLabels

section TinyLabels

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable [Fintype L]

theorem pair_of_two (h : Fintype.card L≤2) {p : Bool → L} {l : L}
    (hs : ∀ y,p y≠l) : p true=p false := by
  by_contra hn
  let f : Option Bool → L := fun | none => l | some y => p y
  have hi : Function.Injective f := by
    rintro (_|(_|_)) (_|(_|_)) <;>
      simp [f,hn,Ne.symm hn,hs,show ∀ y,l≠p y from fun y => Ne.symm (hs y)]
  have hh := Fintype.card_le_of_injective f hi
  rw [Fintype.card_option,Fintype.card_bool] at hh
  omega

omit [Fintype L] in
theorem bool_injective {p : Bool → L} (h : p true≠p false) :
    Function.Injective p := by
  intro a b he
  cases a <;> cases b
  · rfl
  · exact (h he.symm).elim
  · exact (h he).elim
  rfl

theorem pair_of_three (h : Fintype.card L≤3) {p q : Bool → L}
    (hp : p true≠p false) (hs : ∀ y z,p y≠q z) : q true=q false := by
  by_contra hn
  let f : Bool × Bool → L := fun v => if v.1 then p v.2 else q v.2
  have hi : Function.Injective f := by
    rintro ⟨a,y⟩ ⟨b,z⟩ he
    cases a <;> cases b
    · exact congrArg (fun i => (false,i)) (bool_injective hn he)
    · exact (hs z y he.symm).elim
    · exact (hs y z he).elim
    exact congrArg (fun i => (true,i)) (bool_injective hp he)
  have hh := Fintype.card_le_of_injective f hi
  rw [Fintype.card_prod,Fintype.card_bool] at hh
  omega

theorem keep_u_lower (hl : Fintype.card L≤2) (F : Fog J H) (D : VectorTables J M K L)
    (m : M) : baseW F≤fogCost F (vectorRow D m) := by
  by_contra! hn
  have hs := split_needed F (hn.trans ((base_range _).2.trans_lt (by norm_num)))
  have he : ∀ r,exitAt D m r true=exitAt D m r false := by
    intro r
    cases r
    · exact pair_of_two hl (fun y => Ne.symm (hs true y))
    exact pair_of_two hl (fun y => hs y true)
  exact (not_le.mpr hn)
    ((le_fair (fun r => side_loop F (he r))).trans (missing_sideW F D m))

theorem three_loop (hl : Fintype.card L≤3) (F : Fog J H) {D : VectorTables J M K L}
    {m : M} (h : fogCost F (vectorRow D m)<32) :
    ∃ r,exitAt D m r true=exitAt D m r false := by
  by_cases ht : exitAt D m true true=exitAt D m true false
  · exact ⟨true,ht⟩
  exact ⟨false,pair_of_three hl ht (split_needed F h)⟩

theorem three_signs (hl : Fintype.card L≤3) (F : Fog J H) {D : VectorTables J M K L}
    {m : M} (h : fogCost F (vectorRow D m)≤17) : uniformU D m := by
  obtain ⟨r,hr⟩ := three_loop hl F (h.trans_lt (by norm_num))
  apply forced_u F
  linarith only [h,(base_range F).1,side_loop F hr,fair_control (w_nonneg F D m) r]

end TinyLabels

section TinyPay

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

def keepZero (J : Type) [Fintype J] : VectorTables J Unit Unit Unit where
  first _ := axis
  hand _ _ := ()
  second _ := staticPanel J
  save _ _ := ()
  decode _ := ⟨0,0⟩

def keepU (J : Type) [Fintype J] : VectorTables J Unit Bool Bool where
  first _ := axis
  hand _ z := z
  second _ := staticPanel J
  save z _ := z
  decode z := ⟨8*sg z,0⟩

def keepY (J : Type) [Fintype J] : VectorTables J Unit Unit Bool where
  first _ := axis
  hand _ _ := ()
  second _ := staticPanel J
  save _ y := y
  decode y := ⟨0,ray J (sg y*4)⟩

theorem keep_zero_cost (F : Fog J H) :
    fogCost F (vectorRow (keepZero J) ())=64+baseW F := by
  have he := keep_none_formula F axis (fun _ => staticPanel J) ⟨0,0⟩
  exact he.trans (by simp)

theorem keep_y_cost (F : Fog J H) :
    fogCost F (vectorRow (keepY J) ())=48+baseW F := by
  let f : Bool → VectorReply J := fun y => ⟨0,ray J (sg y*4)⟩
  have ha (y : Bool) : widths f y=4 := by
    simp only [f,widths,ray_norm,abs_mul,sg_abs]
    norm_num
  have he : bladePrint f none=4 := by
    simp only [bladePrint,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,f,ray]
    norm_num [sg]
  refine (keep_y_formula F axis (staticPanel J) f).trans ?_
  rw [he]
  simp only [radialSpread,radialMean,fair,ha,staticPanel]
  change 64+baseW F+((0:ℝ)^2+0^2)/2+((4+4)/2:ℝ)^2+(((4:ℝ)-4)/2)^2-8*1*4=_
  ring

def oneEmb (A : Type) [Nonempty A] : Unit ↪ A :=
  ⟨fun _ => Classical.ofNonempty,fun _ _ _ => Subsingleton.elim _ _⟩

theorem card_one_type (A : Type) [Fintype A] (h : Fintype.card A=1) : Subsingleton A :=
  ⟨fun i j => Finset.card_le_one.mp (show (Finset.univ : Finset A).card≤1 from h.le) _ (Finset.mem_univ i) _
    (Finset.mem_univ j)⟩

variable [Nonempty M]

theorem public_one_last [Nonempty K] [Nonempty L] [Fintype L] (online : Bool)
    (W : List I → Fog J H) (hl : Fintype.card L=1) (E : ℝ) :
    fogFits online W M K L E ↔ ∀ w,64+baseW (W w)≤E := by
  constructor
  · rintro ⟨f,T,_,h⟩
    let _ := card_one_type L hl
    exact fun w => (keep_none_lower _ _ _).trans (h w)
  intro h
  exact fog_extend (oneEmb M) (oneEmb K) (oneEmb L)
    ⟨_,keepZero J,one_name I Unit online (),fun w => (keep_zero_cost _).trans_le (h w)⟩

theorem public_one_middle [Nonempty K] [Fintype K] [Fintype L] (online : Bool)
    (W : List I → Fog J H) (hk : Fintype.card K=1) (hl : 2≤Fintype.card L) (E : ℝ) :
    fogFits online W M K L E ↔ ∀ w,48+baseW (W w)≤E := by
  constructor
  · rintro ⟨f,T,_,h⟩
    let _ := card_one_type K hk
    exact fun w => (keep_y_lower _ _ _).trans (h w)
  intro h
  exact fog_extend (oneEmb M) (oneEmb K) (Classical.choice (pair_embed hl))
    ⟨_,keepY J,one_name I Unit online (),fun w => (keep_y_cost _).trans_le (h w)⟩

theorem public_two_last [Fintype K] [Fintype L] (online : Bool)
    (W : List I → Fog J H) (hk : 2≤Fintype.card K) (hl : Fintype.card L=2) (E : ℝ) :
    fogFits online W M K L E ↔ ∀ w,baseW (W w)≤E := by
  constructor
  · rintro ⟨f,T,_,h⟩
    exact fun w => (keep_u_lower hl.le _ _ _).trans (h w)
  intro h
  exact fog_extend (oneEmb M) (Classical.choice (pair_embed hk))
    (Classical.choice (pair_embed hl.ge)) ⟨_,keepU J,one_name I Unit online (),fun w =>
    (keep_u_formula _ (fun _ => staticPanel J)).trans_le (h w)⟩

end TinyPay

end Feedback

#print axioms Feedback.pass_exact
#print axioms Feedback.pass_writes
#print axioms Feedback.pass_row
#print axioms Feedback.fog_extend
#print axioms Feedback.one_name
#print axioms Feedback.keep_none_formula
#print axioms Feedback.keep_none_lower
#print axioms Feedback.keep_y_formula
#print axioms Feedback.keep_y_lower
#print axioms Feedback.keep_u_formula
#print axioms Feedback.pair_of_two
#print axioms Feedback.bool_injective
#print axioms Feedback.pair_of_three
#print axioms Feedback.keep_u_lower
#print axioms Feedback.three_loop
#print axioms Feedback.three_signs
#print axioms Feedback.keep_zero_cost
#print axioms Feedback.keep_y_cost
#print axioms Feedback.card_one_type
#print axioms Feedback.public_one_last
#print axioms Feedback.public_one_middle
#print axioms Feedback.public_two_last
