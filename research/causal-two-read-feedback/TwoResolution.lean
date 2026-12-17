import TwoBudget

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section Resolution

def quant (n : ℕ) := (1/(2*(n:ℝ)))^2

def mesh {n : ℕ} (i : Fin (n+1)) : ℝ := (i.val:ℝ)/n

variable {n : ℕ}

theorem mesh_safe (hn : 0<n) (i : Fin (n+1)) : unitPt (mesh i) := by
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  refine ⟨by unfold mesh;positivity,(div_le_one hp).mpr ?_⟩
  exact_mod_cast Nat.le_of_lt_succ i.isLt

theorem mesh_apart (hn : 0<n) {i j : Fin (n+1)} (h : i≠j) :
    quant n≤splitSq (mesh i) (mesh j) := by
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  have hh : (1:ℝ)≤|(i.val:ℝ)-j.val| := by
    rcases lt_or_gt_of_ne h with h|h
    · have he : (i.val:ℝ)+1≤j.val := by exact_mod_cast (show i.val+1≤j.val from h)
      linarith only [he,neg_le_abs ((i.val:ℝ)-j.val)]
    have he : (j.val:ℝ)+1≤ i.val := by exact_mod_cast (show j.val+1≤ i.val from h)
    linarith only [he,le_abs_self ((i.val:ℝ)-j.val)]
  unfold quant splitSq mesh
  rw [sq_le_sq,←sub_div,abs_of_pos (by positivity : (0:ℝ)<1/(2*n)),abs_div,abs_div,abs_of_pos hp,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  field_simp
  exact hh

theorem mesh_bill {M : Type} [Fintype M] {C : ℝ}
    (f : Action → M) (hp : ∀ x y,f x=f y → splitSq x.val y.val≤C) :
    quant (Fintype.card M)≤C := by
  let n:=Fintype.card M
  let m:=f ⟨0,by norm_num [unitPt]⟩
  have hn : 0<n := Fintype.card_pos_iff.mpr ⟨m⟩
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (n+1) => f ⟨mesh i,mesh_safe hn i⟩) (by simp [n])
  exact (mesh_apart hn hne).trans (hp ⟨_,mesh_safe hn i⟩ ⟨_,mesh_safe hn j⟩ he)

theorem quantize_lower {M : Type} [Fintype M] {a : M → ℝ} {C : ℝ}
    (h : ∀ x,unitPt x → ∃ m,(a m-x)^2≤C) : quant (Fintype.card M)≤C := by
  choose f hf using fun x : Action => h x x.property
  apply mesh_bill f
  intro x y he
  have hh := hf x
  rw [he] at hh
  linarith only [hh,hf y,split_bound x.val y.val (a (f y))]

theorem quant_decreases {m : ℕ} (hm : 0<m) (hle : m≤n) : quant n≤quant m := by
  unfold quant
  have hp : (0:ℝ)<m := by exact_mod_cast hm
  have h : (m:ℝ)≤n := by exact_mod_cast hle
  exact pow_le_pow_left₀ (by positivity)
    (one_div_le_one_div_of_le (by positivity) (by linarith only [h])) _

end Resolution

section FirstPrice

variable {M K L : Type} [Fintype M] {I : Panel M} {B : Book M K}
    {P : Model} {d : Profile} {s e online : Bool} {C : ℝ}
    {D : Device M K L} {m : M}

omit [Fintype M] in
theorem first_cost (P : Model) (d : Profile) (B : Book M K) (m : M) (x : ℝ) (e : Bool) :
    d.offset+((B.start m).val-x)^2≤B.bill P d x e m :=
  le_add_of_nonneg_right (mul_nonneg (mass_pos d).1.le
    (le_fair (fun z => toll_nonneg P x e (d.lane z) (B.act (B.put m (d.lane z))))))

theorem panel_price (h : spans I s) (hv : valid I B P d C) (he : enabled s e) :
    d.offset+quant (rows I e).card≤C := by
  have hh (x : ℝ) (hx : unitPt x) :
      ∃ m : ↥(rows I e), ((B.start m.val).val-x)^2≤C-d.offset := by
    obtain ⟨j,hj⟩ := h _ he _ hx
    exact ⟨⟨j,in_row.mpr hj.1⟩,by
      change ((B.start j).val-x)^2≤_
      linarith only [first_cost P d B j x e,holds_pay hv hj]⟩
  have he' := quantize_lower (a:=fun m : ↥(rows I e) => (B.start m.val).val) hh
  rw [Fintype.card_coe] at he'
  linarith only [he']

def commonSize (s : Bool) (m : ℕ) := if s then m/2 else m

theorem minimum_rows (h : spans I s) (hv : valid I B P d C) (hc : C<d.offset+d.mass) :
    0<commonSize s (Fintype.card M) ∧
      d.offset+quant (commonSize s (Fintype.card M))≤C := by
  have hs : ∃ e,enabled s e ∧ (rows I e).card≤commonSize s (Fintype.card M) := by
    cases s
    · exact ⟨true,Or.inr rfl,Finset.card_le_univ _⟩
    have hw := row_cap hv hc
    unfold commonSize
    simp only [ite_true]
    by_cases hh : (rows I true).card≤Fintype.card M/2
    · exact ⟨true,Or.inr rfl,hh⟩
    exact ⟨false,Or.inl rfl,by omega⟩
  obtain ⟨e,he,hh⟩ := hs
  have hp := Finset.card_pos.mpr (rows_live h he)
  exact ⟨hp.trans_le hh,(add_le_add_right (quant_decreases hp hh) _).trans
    (panel_price h hv he)⟩

theorem price_two [Fintype L] (hl : Fintype.card L=2)
    (h : serves online s P C D) : 32+quant (Fintype.card M)≤C := by
  obtain ⟨u,hu,_⟩ := h
  let U (m : M) := {x : ℝ | ((D.first m).val-x)^2≤C-32}
  have hc : IsClosed (⋃ m,U m) := isClosed_iUnion_of_finite fun m =>
    isClosed_le (by fun_prop) continuous_const
  have hw (w : Word) (_ : signAt s w=true) : coord w∈⋃ m,U m := by
    refine Set.mem_iUnion.mpr ⟨u w,?_⟩
    change ((D.first (u w)).val-coord w)^2≤_
    linarith only [hu w,two_outputs hl P (coord_in w) (signAt s w) D (u w)]
  have hf (x : ℝ) (hx : unitPt x) := Set.mem_iUnion.mp
    (dense_extend (s:=s) (e:=true) (Or.inr rfl) hc hw hx)
  have hq := quantize_lower (a:=fun m => (D.first m).val) (C:=C-32) hf
  linarith only [hq]

end FirstPrice

section ShortPolicies

def blank : Probe := ⟨0,0,by norm_num [bounded],by norm_num [bounded]⟩

def zeroAct : Action := ⟨0,by norm_num [unitPt]⟩

def keepLater : Device Unit Unit Bool where
  first _ := zeroAct
  hand _ _ := ()
  second _ := blank
  save _ y := y
  reply y := (false,y)

def keepEarlier {M : Type} (a : M → Action) : Device M Bool Bool where
  first := a
  hand _ z := z
  second _ := blank
  save z _ := z
  reply z := (z,false)

theorem later_price {M K L : Type} [Subsingleton K] {D : Device M K L}
    {P : Model} {s online : Bool} {C : ℝ} (h : serves online s P C D) :
    65+P.β≤C := by
  obtain ⟨u,hu,_⟩ := h
  let j:= D.hand (u []) false
  let b:= D.second j
  have hc : IsClosed {x | singleCost P x b≤C} := by
    apply isClosed_le _ continuous_const
    unfold singleCost
    have h' := shape_continuous P
    fun_prop
  have h' (x : ℝ) (hx : unitPt x) : singleCost P x b≤C :=
    dense_extend (s:=s) (e:=true) (Or.inr rfl) hc
      (fun w _ => (single_hand P (coord_in w) (signAt s w) D (u w) j).trans (hu w)) hx
  have hl := h' 0 (by norm_num [unitPt])
  have hh := h' P.c ⟨(pivot_pos P).le,P.right.le⟩
  rw [singleCost,shape_edge] at hl
  rw [singleCost,shape_center] at hh
  linarith only [hl,hh,sq_nonneg b.route,mul_nonneg P.weight.le (sq_nonneg b.focus)]

theorem later_attained (P : Model) (online s : Bool) :
    serves online s P (65+P.β) keepLater := by
  let F : Process Unit := ⟨(),fun _ _ => ()⟩
  refine ⟨F.run,?_,fun _ => ⟨F,rfl⟩⟩
  intro w
  rw [only_second P _ _ (b:=blank) (r:=fun _ => false) (fun _ => rfl) (fun _ _ => rfl)]
  have hp := shape_range P (coord_in w)
  have hh : P.shape (coord w)^2≤1 :=
    by nlinarith only [sq_le_sq.mpr ((abs_le.mpr hp).trans (le_abs_self 1))]
  simp only [singleCost,blank,zero_sub,neg_sq]
  linarith only [mul_le_mul_of_nonneg_left hh P.weight.le]

theorem earlier_exact {M : Type} (P : Model) (a : M → Action) (m : M) (x : ℝ) (e : Bool) :
    regret P x e (row (keepEarlier a) m)=32+((a m).val-x)^2 :=
  only_first P x e (r:=fun _ => false) fun _ _ => rfl

end ShortPolicies

section Bins

variable {m : ℕ}

def slotStep (j : Fin m) (z : Bool) : Fin m :=
  ⟨(j.val+(if z then m else 0))/2,by split <;> omega⟩

def binRun (hm : 0<m) : Process (Fin m) :=
  ⟨⟨0,hm⟩,fun j a => slotStep j a.1⟩

def binAim (j : Fin m) : Action :=
  ⟨(j.val+1/2:ℝ)/m,by
    have hh : (j.val:ℝ)+1≤m := by exact_mod_cast j.isLt
    have hp : (0:ℝ)<m := by linarith only [hh,Nat.cast_nonneg (α:=ℝ) j.val]
    exact ⟨by positivity,(div_le_one hp).mpr (by linarith only [hh])⟩⟩

def inBin (x : ℝ) (j : Fin m) := (j.val:ℝ)≤m*x ∧ m*x<(j.val:ℝ)+1

theorem slot_step {x : ℝ} {j : Fin m} (h : inBin x j) (i : Bool) :
    inBin (step x i) (slotStep j i) := by
  let k:= j.val+(if i then m else 0)
  have hl : 2*((k/2:ℕ):ℝ)≤(k:ℝ) := by exact_mod_cast (show 2*(k/2)≤k by omega)
  have hu : (k:ℝ)≤2*((k/2:ℕ):ℝ)+1 := by exact_mod_cast (show k≤2*(k/2)+1 by omega)
  change ((k/2:ℕ):ℝ)≤m*step x i ∧ m*step x i<((k/2:ℕ):ℝ)+1
  have hh : (k:ℝ)≤2*m*step x i ∧ 2*m*step x i<(k:ℝ)+1 := by
    cases i <;> simp only [step,k,Bool.false_eq_true,ite_false,ite_true,Nat.cast_add,Nat.cast_zero]
      <;> constructor <;> linarith only [h.1,h.2]
  constructor <;> linarith only [hl,hu,hh.1,hh.2]

theorem bin_realized (hm : 0<m) (w : Word) :
    inBin (coord w) ((binRun hm).run w) := by
  induction w with
  | nil => norm_num [Process.run,inBin,binRun,coord]
  | cons a w ih => exact slot_step ih a.1

theorem bin_accuracy {x : ℝ} {j : Fin m} (h : inBin x j) :
    ((binAim j).val-x)^2≤quant m := by
  have hp : (0:ℝ)<m := by exact_mod_cast ((Nat.zero_le j.val).trans_lt j.isLt)
  have he : |(j.val+1/2:ℝ)/m-x|≤1/(2*m) := by
    rw [abs_le]
    constructor <;> field_simp <;> linarith only [h.1,h.2]
  exact sq_le_sq.mpr (he.trans (le_abs_self _))

theorem earlier_attained (P : Model) (s online : Bool) (hm : 0<m) :
    serves online s P (32+quant m) (keepEarlier (M:=Fin m) binAim) := by
  refine ⟨(binRun hm).run,?_,fun _ => ⟨_,rfl⟩⟩
  intro w
  rw [earlier_exact]
  exact add_le_add_right (bin_accuracy (bin_realized hm w)) _

end Bins

section Lipschitz

variable {P : Model} {d : Profile} {x y : ℝ} {n i : ℕ}

theorem shape_lip (P : Model) (hx : unitPt x) (hy : unitPt y) :
    |P.shape x-P.shape y|≤4/P.c*|x-y| := by
  have hp := pivot_pos P
  have hh : |x+y-2*P.c|≤2*P.c := abs_le.mpr
    ⟨by linarith only [hx.1,hy.1],by linarith only [hx.2,hy.2,P.left]⟩
  have he : P.shape x-P.shape y= -2/P.c^2*(x+y-2*P.c)*(x-y) := by
    unfold Model.shape
    field_simp
    ring
  rw [he,abs_mul,abs_mul,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (by positivity : (0:ℝ)<P.c^2)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  field_simp
  linarith only [hh]

theorem price_small (P : Model) (d : Profile) : 16*priceScale P d≤P.c^2 := by
  have hm := mul_le_of_le_one_left P.weight.le (mass_pos d).2.1
  unfold priceScale
  linarith only [hm,P.small]

theorem weighted_shape (P : Model) (d : Profile) (hx : unitPt x) (hy : unitPt y) :
    priceScale P d*(P.shape x-P.shape y)^2≤(x-y)^2 := by
  have hp := pivot_pos P
  have he := sq_le_sq.mpr ((shape_lip P hx hy).trans (le_abs_self _))
  rw [mul_pow,sq_abs] at he
  refine (mul_le_mul_of_nonneg_left he (price_pos P d).le).trans ?_
  rw [←mul_assoc]
  apply mul_le_of_le_one_left (sq_nonneg _)
  field_simp
  linarith only [price_small P d]

theorem residual_root (P : Model) (d : Profile) (hx : unitPt x) (hy : unitPt y)
    (hi : i<n) (ht : P.shape y∈Set.Icc (bottom d.both n i) (top d.both n i)) :
    priceScale P d*residual d.both n i (P.shape x)≤
      (√(priceScale P d*floorCost d.both n)+|x-y|)^2 := by
  let p:=priceScale P d
  let u:=P.shape y-midpointAt d.both n i
  let v:=P.shape x-P.shape y
  have hp : 0<p := price_pos P d
  have hu : p*(u^2+halfShift d.both n i^2)≤p*floorCost d.both n :=
    mul_le_mul_of_nonneg_left (residual_pay _ hi ht) hp.le
  have hv : p*v^2≤(x-y)^2 := weighted_shape P d hx hy
  have hf := floor_pos d.both (show 0<n by omega)
  have ht' : 0≤p*floorCost d.both n := by positivity
  have h₁ : p*u^2≤p*floorCost d.both n := by
    linarith only [hu,mul_nonneg hp.le (sq_nonneg (halfShift d.both n i))]
  have hz : p*u*v≤√(p*floorCost d.both n)*|x-y| := by
    have h₀ : (p*u*v)^2≤(√(p*floorCost d.both n)*|x-y|)^2 := by
      rw [mul_pow (√(p*floorCost d.both n)),Real.sq_sqrt ht',sq_abs]
      linarith only [mul_le_mul h₁ hv (by positivity) ht']
    exact (le_abs_self _).trans ((sq_le_sq.mp h₀).trans_eq (abs_of_nonneg (by positivity)))
  change p*((P.shape x-midpointAt d.both n i)^2+halfShift d.both n i^2)≤
    (√(p*floorCost d.both n)+|x-y|)^2
  rw [show P.shape x-midpointAt d.both n i=u+v by unfold u v;ring]
  linarith only [hu,hv,hz,Real.sq_sqrt ht',sq_abs (x-y)]

end Lipschitz

section Uniform

abbrev Context (s : Bool) := {e : Bool // s=true ∨ e=true}

variable {n m : ℕ} {s : Bool}

theorem context_count (s : Bool) : Fintype.card (Context s)=if s then 2 else 1 := by
  cases s <;> decide

def prelude (s : Bool) (hm : 0<m) : Process (Context s × Fin m) where
  beginAt := (⟨true,Or.inr rfl⟩,(binRun hm).beginAt)
  update w a := (⟨method s a.2,method_valid _ _⟩,slotStep w.2 a.1)

theorem prelude_sign (s : Bool) (hm : 0<m) (w : Word) :
    ((prelude s hm).run w).1.val=signAt s w := by
  cases w <;> rfl

theorem prelude_bin (s : Bool) (hm : 0<m) (w : Word) :
    ((prelude s hm).run w).2=(binRun hm).run w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (fun j => slotStep j a.1) ih

def tilePick (P : Model) (d : Profile) (hn : 0<n) (a : Action) : ℕ :=
  Classical.choose (tile_choice d.both hn (shape_range P a.property))

theorem tile_spec (P : Model) (d : Profile) (hn : 0<n) (a : Action) :
    let i:=tilePick P d hn a
    i<n ∧ P.shape a.val∈Set.Icc (bottom d.both n i) (top d.both n i) :=
  Classical.choose_spec (tile_choice d.both hn (shape_range P a.property))

def uniformPlan (P : Model) (s : Bool) (d : Profile) (m : ℕ) (hn : 0<n) :
    Plan (Context s × Fin m) s (fun _ => n) where
  aim v := binAim v.2
  who v := v.1.val
  slot v := tilePick P d hn (binAim v.2)
  known v := v.1.property
  validSlot v := (tile_spec P d hn (binAim v.2)).1

def uniformBill (P : Model) (d : Profile) (n m : ℕ) :=
  d.offset+quant m+(√(priceScale P d*floorCost d.both n)+1/(2*m))^2

theorem uniform_accuracy (P : Model) (d : Profile) (hn : 0<n) {j : Fin m}
    {x : ℝ} (hx : unitPt x) (hj : inBin x j) :
    loadAt P d n (tilePick P d hn (binAim j)) x (binAim j)≤uniformBill P d n m := by
  obtain ⟨hi,ht⟩ := tile_spec P d hn (binAim j)
  have he := bin_accuracy hj
  have hh := sq_le_sq.mp he
  rw [abs_sub_comm,abs_of_nonneg (by positivity : (0:ℝ)≤1/(2*m))] at hh
  exact add_le_add (add_le_add_right he _)
    ((residual_root P d hx (binAim j).property hi ht).trans
      (pow_le_pow_left₀ (by positivity) (add_le_add_right hh _) _))

theorem uniform_attained (P : Model) (s online : Bool) (d : Profile)
    (hn : 0<n) (hm : 0<m) :
    serves online s P (uniformBill P d n m)
      (deploy d (planBook d (uniformPlan P s d m hn))) := by
  refine ⟨(prelude s hm).run,?_,fun _ => ⟨_,rfl⟩⟩
  intro w
  rw [←prelude_sign s hm w]
  refine (plan_regret P d (uniformPlan P s d m hn) ((prelude s hm).run w) (coord w)).trans_le ?_
  apply uniform_accuracy P d hn (coord_in w)
  rw [prelude_bin]
  exact bin_realized hm w

end Uniform

section FixedBill

def averageFocus (d : Profile) (b : Bool → Probe) :=
  center (b (d.lane false)).focus (b (d.lane true)).focus

def routeCost (e : Bool) (d : Profile) (b : Bool → Probe) :=
  d.mass*fair (fun i => ((b (d.lane i)).route-sg e*sg (d.lane i))^2)

def fixedCharge (P : Model) (d : Profile) (r t a x : ℝ) :=
  d.offset+r+(a-x)^2+priceScale P d*(t-P.shape x)^2

def fixedFloor (P : Model) (d : Profile) (r : ℝ) := d.offset+r+priceScale P d

theorem fixed_bias (d : Profile) (b : Bool → Probe) :
    2*d.mass≤routeCost false d b+routeCost true d b := by
  have he (i : Bool) := mul_nonneg (mass_pos d).1.le (sq_nonneg (b (d.lane i)).route)
  simp only [routeCost,fair,show sg false= -1 by rfl,show sg true=1 by rfl]
  have hf (i : Bool) := congrArg (fun c => d.mass*c) (sg_sq (d.lane i))
  linarith only [he true,he false,hf true,hf false]

theorem focus_range (d : Profile) (b : Bool → Probe) : bounded (averageFocus d b) :=
  center_bounded (b _).hfocus (b _).hfocus

theorem fixed_decomposition (P : Model) (d : Profile) (x : ℝ) (e : Bool)
    (a : Action) (b : Bool → Probe) :
    charge P d x e a b=fixedCharge P d (routeCost e d b) (averageFocus d b) a.val x+
      priceScale P d*splitSq (b (d.lane false)).focus (b (d.lane true)).focus := by
  simp only [charge,fair,Model.toll,fixedCharge,routeCost,priceScale,averageFocus,center,splitSq]
  ring

theorem fixed_reduction (P : Model) (d : Profile) (x : ℝ) (e : Bool)
    (a : Action) (b : Bool → Probe) {r : ℝ} (hr : r≤routeCost e d b) :
    fixedCharge P d r (averageFocus d b) a.val x≤charge P d x e a b := by
  rw [fixed_decomposition]
  unfold fixedCharge splitSq
  linarith only [hr,mul_nonneg (price_pos P d).le
    (sq_nonneg (((b (d.lane false)).focus-(b (d.lane true)).focus)/2))]

def fixedFit {M : Type} (I : Panel M) (A : M → Action)
    (P : Model) (d : Profile) (C : ℝ) (e : Bool) (r t : ℝ) :=
  ∀ m x,holds I m e x → fixedCharge P d r t (A m).val x≤C

theorem fixed_limit {M : Type} {I : Panel M} {A : M → Action}
    {s e : Bool} {P : Model} {d : Profile} {C r t : ℝ}
    (h : spans I s) (he : enabled s e) (hf : fixedFit I A P d C e r t) :
    fixedFloor P d r+2*priceScale P d*|t|≤C := by
  obtain ⟨i,hi⟩ := h _ he 0 (by norm_num [unitPt])
  obtain ⟨j,hj⟩ := h _ he P.c ⟨(pivot_pos P).le,P.right.le⟩
  have ha := hf _ _ hi
  have hb := hf _ _ hj
  rw [fixedCharge,shape_edge] at ha
  rw [fixedCharge,shape_center] at hb
  unfold fixedFloor
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
    linarith only [ha,sq_nonneg ((A i).val-0),mul_nonneg (price_pos P d).le (sq_nonneg t)]
  rw [abs_of_nonpos ht]
  linarith only [hb,sq_nonneg ((A j).val-P.c),mul_nonneg (price_pos P d).le (sq_nonneg t)]

end FixedBill

section Sparse

variable {M K : Type} {I : Panel M} {B : Book M K}
    {P : Model} {d : Profile} {C t : ℝ} {e : Bool}

theorem fixed_minimum {A : M → Action} {r : ℝ} (h : spans I true)
    (hf : fixedFit I A P d C e r t) : fixedFloor P d r≤C :=
  (le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (by norm_num) (price_pos P d).le) (abs_nonneg t))).trans
    (fixed_limit h (Or.inl rfl) hf)

theorem choose_method (d : Profile) (b : Bool → Probe) :
    ∃ e,d.mass≤routeCost e d b := by
  by_contra! h
  linarith only [h true,h false,fixed_bias d b]

theorem two_lines [Fintype K] (hK : Fintype.card K=2) (h : spans I true)
    (hv : valid I B P d C) :
    ∃ e t, bounded t ∧ fixedFit I B.start P d C e d.mass t := by
  obtain ⟨m,hm⟩ := h true (Or.inr rfl) 0 (by norm_num [unitPt])
  have hr := (hv _ _ hm.1).2.2.2.1
  have hb : Function.Bijective (B.put m) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨Function.LeftInverse.injective (show Function.LeftInverse B.tag (B.put m) from hr),
        by rw [Fintype.card_bool,hK]⟩
  let b (z : Bool) := B.act (B.put m z)
  obtain ⟨e,he⟩ := choose_method d b
  refine ⟨e,averageFocus d b,focus_range _ _,?_⟩
  intro n x hx
  have eq : B.put n=B.put m := by
    funext z
    obtain ⟨y,hy⟩ := hb.surjective (B.put n z)
    have hu := reuse_tag hv hm.1 hx.1 hy
    exact hy.symm.trans (congrArg (B.put m) hu)
  have hu := holds_pay hv hx
  unfold Book.bill at hu
  rw [eq] at hu
  exact (fixed_reduction P d x e (B.start n) b he).trans hu

theorem sparse_floor [Fintype K] (hK : Fintype.card K=2)
    (h : spans I true) (hv : valid I B P d C) : fixedFloor P d d.mass≤C := by
  obtain ⟨_,_,_,hf⟩ := two_lines hK h hv
  exact fixed_minimum h hf

def sparseBook (A : M → Action) : Book M Bool :=
  ⟨A,fun _ z => z,fun _ => blank,id⟩

theorem sparse_exact (P : Model) (d : Profile) (A : M → Action) (x : ℝ) (e : Bool) (m : M) :
    regret P x e (row (deploy d (sparseBook A)) m)=fixedCharge P d d.mass 0 (A m).val x := by
  have hr : readable (sparseBook A) m := fun _ => rfl
  rw [deploy_bill P d x e hr]
  simp only [Book.bill,sparseBook,charge,fair,Model.toll,blank,fixedCharge,priceScale,
    zero_sub,neg_sq,mul_pow,sg_sq]
  ring

end Sparse

section ThreeRigidity

variable {M K : Type} {I : Panel M} {B : Book M K}
    {P : Model} {d : Profile} {C : ℝ} {m n : M} {e f : Bool}

theorem route_paid (hv : valid I B P d C) (ha : I.active m e) :
    d.offset+routeCost e d (fun z => B.act (B.put m z))≤C := by
  have h := holds_pay hv (holds_left hv ha)
  simp only [Book.bill,fixed_decomposition,fixedCharge,splitSq] at h
  have hn (t : ℝ) := mul_nonneg (price_pos P d).le (sq_nonneg t)
  let t (z : Bool) := B.act (B.put m z)
  linarith only [h,sq_nonneg ((B.start m).val-I.lo m e),hn (averageFocus d t-P.shape (I.lo m e)),
    hn (((t (d.lane false)).focus-(t (d.lane true)).focus)/2)]

theorem same_hands (hv : valid I B P d C) (hc : C<d.offset+d.mass)
    (ha : I.active m e) (hb : I.active n f) (hh : B.put m=B.put n) :
    e=f := by
  have hA := route_paid hv ha
  have hB := route_paid hv hb
  rw [hh] at hA
  have hu := fixed_bias d (fun z => B.act (B.put n z))
  cases e <;> cases f <;> first | rfl | linarith only [hu,hA,hB,hc]

theorem few_tags [Fintype K] (B : Book M K) (hk : Fintype.card K=3) :
    ∃ z, ∀ j k,B.tag j=z → B.tag k=z → j=k := by
  classical
  let U (z : Bool) := Finset.univ.filter fun j => B.tag j=z
  have hu : Disjoint (U false) (U true) := by simp [Finset.disjoint_left,U]
  have he := apart_card hu
  have hh : ∃ z,(U z).card≤1 := by
    by_cases h : (U false).card≤1
    · exact ⟨_,h⟩
    exact ⟨true,by omega⟩
  obtain ⟨z,h⟩ := hh
  refine ⟨z,fun j k hj hk => Finset.card_le_one.mp h _ ?_ _ ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩

theorem three_rows [Fintype K] (hk : Fintype.card K=3) (h : spans I true)
    (hv : valid I B P double C) (hc : C<1) :
    ∃ (z : Bool) (p : Bool → Bool → K),
      p false z=p true z ∧ ∀ m e,I.active m e → B.put m=p e := by
  obtain ⟨z,hz⟩ := few_tags B hk
  have ha (e : Bool) : ∃ j,I.active j e := by
    obtain ⟨j,hj⟩ := h e (Or.inl rfl) 0 (by norm_num [unitPt])
    exact ⟨j,hj.1⟩
  choose j hj using ha
  have h₀ {a b : M} {u v : Bool} (hu : I.active a u) (hv' : I.active b v) :
      B.put a z=B.put b z :=
    hz _ _ ((hv _ _ hu).2.2.2.1 z) ((hv _ _ hv').2.2.2.1 z)
  have h₁ {a b : M} {u v : Bool} (hu : I.active a u) (hv' : I.active b v)
      (he : B.put a (!z)=B.put b (!z)) : u=v := by
    apply same_hands hv (by simpa [double,Profile.offset,Profile.mass] using hc) hu hv'
    funext y
    by_cases hh : y=z
    · rw [hh,h₀ hu hv']
    rw [Bool.eq_not_of_ne hh,he]
  let g : Option Bool → K := fun o => o.elim (B.put (j true) z) (fun e => B.put (j e) (!z))
  have hi : Function.Injective g := by
    rintro (_|u) (_|v) h'
    · rfl
    · exact False.elim ((Bool.not_eq_not.mpr rfl) (reuse_tag hv (hj true) (hj v) h'))
    · exact False.elim ((Bool.not_eq_not.mpr rfl) (reuse_tag hv (hj true) (hj u) h'.symm))
    exact congrArg some (h₁ (hj u) (hj v) h')
  have hs := ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hi,by simp [hk]⟩).surjective
  refine ⟨z,fun e => B.put (j e),h₀ (hj false) (hj true),?_⟩
  intro m e hm
  funext y
  by_cases hy : y=z
  · rw [hy]
    exact h₀ hm (hj e)
  rw [Bool.eq_not_of_ne hy]
  obtain ⟨_|v,hv'⟩ := hs (B.put m (!z))
  · exact False.elim (hy (by rw [Bool.eq_not_of_ne hy];exact (reuse_tag hv (hj true) hm hv').symm))
  have he := h₁ (hj v) hm hv'
  subst v
  exact hv'.symm

end ThreeRigidity

section ThreeLines

variable {M K : Type} {I : Panel M} {B : Book M K}
    {P : Model} {C : ℝ}

theorem shared_cost {b : Bool → Bool → Probe} {z : Bool} (h : b false z=b true z) :
    1≤routeCost false double (b false)+routeCost true double (b true) := by
  have he (e : Bool) :
      ((b e z).route-sg e*sg z)^2≤2*routeCost e double (b e) := by
    change _≤2*(1*fair (fun u => ((b e u).route-sg e*sg u)^2))
    rw [fair_reindex _ z]
    linarith only [sq_nonneg ((b e (!z)).route-sg e*sg (!z))]
  have hh := he false
  rw [h] at hh
  have ht := split_bound (sg false*sg z) (sg true*sg z) (b true z).route
  rw [route_bit,show lossBit false true=1 by rfl] at ht
  linarith only [ht,hh,he true]

theorem three_lines [Fintype K] (hk : Fintype.card K=3) (h : spans I true)
    (hv : valid I B P double C) (hc : C<1) :
    ∃ r t : Bool → ℝ, 1≤r false+r true ∧
      ∀ e,bounded (t e) ∧ fixedFit I B.start P double C e (r e) (t e) := by
  obtain ⟨z,p,hz,he⟩ := three_rows hk h hv hc
  let b (e u : Bool) := B.act (p e u)
  exact ⟨fun e => routeCost e double (b e),fun e => averageFocus double (b e),
    shared_cost (b:=b) (congrArg B.act hz),fun e => ⟨focus_range _ _,by
      intro m x hx
      have hu := holds_pay hv hx
      unfold Book.bill at hu
      rw [he _ _ hx.1] at hu
      exact (fixed_reduction P double x e (B.start m) (b e) le_rfl).trans hu⟩⟩

theorem three_floor [Fintype K] (hk : Fintype.card K=3) (h : spans I true)
    (hv : valid I B P double C) : fixedFloor P double (1/2)≤C := by
  by_cases hc : C<1
  · obtain ⟨r,t,hr,ht⟩ := three_lines hk h hv hc
    have hf := fixed_minimum h (ht false).2
    have hg := fixed_minimum h (ht true).2
    unfold fixedFloor at *
    linarith only [hf,hg,hr]
  unfold fixedFloor
  rw [show double.offset=0 by rfl]
  linarith only [hc,price_cap P double]

def flipProbe (e : Bool) : Probe :=
  ⟨0,sg e,by norm_num [bounded],sg_bounds e⟩

def threeBook (A : M → Action) (g : M → Bool) : Book M (Option Bool) where
  start := A
  put m z := if z then some (g m) else none
  act j := j.elim blank flipProbe
  tag j := j.isSome

theorem three_exact (P : Model) (A : M → Action) (g : M → Bool) (x : ℝ) (m : M) :
    regret P x (g m) (row (deploy double (threeBook A g)) m)=
      fixedCharge P double (1/2) 0 (A m).val x := by
  have hr : readable (threeBook A g) m := by intro z; cases z <;> rfl
  rw [deploy_bill P double x _ hr]
  simp [Book.bill,threeBook,double,charge,Profile.offset,Profile.mass,Profile.lane,
    fair,Model.toll,blank,flipProbe,fixedCharge,priceScale,
    show sg false= -1 by rfl,show sg true=1 by rfl,sg_sq]
  ring

end ThreeLines

section Singleton

theorem atZero : unitPt 0 := by norm_num [unitPt]
theorem atOne : unitPt 1 := by norm_num [unitPt]

def oneCharge (P : Model) (d : Profile) (s : Bool) := bottleneck P d 0 true 1 (!s)

def firstShared (P : Model) (s : Bool) := sharing P atZero true atOne (!s)

theorem enabled_end (s : Bool) : enabled s (!s) := by
  cases s <;> simp [enabled]

theorem one_min {M K : Type} [Subsingleton M] {I : Panel M}
    {B : Book M K} {s : Bool} {P : Model} {d : Profile} {C : ℝ}
    (h : spans I s) (hv : valid I B P d C) : oneCharge P d s≤C := by
  obtain ⟨m,hm⟩ := h _ (Or.inr rfl) _ atZero
  obtain ⟨n,hn⟩ := h _ (enabled_end s) _ atOne
  rw [Subsingleton.elim n m] at hn
  exact same_panel hv hm hn

theorem flat_orientation (P : Model) {s e : Bool} (he : enabled s e)
    (x : ℝ) (z : Bool) :
    P.toll x e z ((firstShared P s).act z)=P.toll x true z ((firstShared P s).act z) := by
  cases s
  · rw [he.resolve_left Bool.false_ne_true]
  simp only [firstShared,sharing,between,Bool.not_true,Model.toll,sg_polarity,center,
    show sg false= -1 by rfl,show sg true=1 by rfl]
  cases e <;> cases z <;> norm_num [sg]

theorem shared_orientation (P : Model) (d : Profile) {s e : Bool} (he : enabled s e)
    (x : ℝ) :
    (firstShared P s).bill P d x e ()=(firstShared P s).bill P d x true () := by
  change charge P d x e _ (firstShared P s).act=charge P d x true _ (firstShared P s).act
  simp only [charge,flat_orientation P he]

theorem singleton_attained (P : Model) (d : Profile) (s online : Bool) :
    serves online s P (oneCharge P d s) (deploy d (firstShared P s)) := by
  let F : Process Unit := ⟨(),fun _ _ => ()⟩
  have hh : readable (firstShared P s) () := fun _ => rfl
  have h₀ := (merged_exact P d atZero true atOne (!s)).1
  have h₁ := (merged_exact P d atZero true atOne (!s)).2
  change regret P 0 true (row (deploy d (firstShared P s)) ())=oneCharge P d s at h₀
  change regret P 1 (!s) (row (deploy d (firstShared P s)) ())=oneCharge P d s at h₁
  rw [deploy_bill P d 0 true hh] at h₀
  rw [deploy_bill P d 1 (!s) hh,shared_orientation P d (enabled_end s)] at h₁
  refine ⟨F.run,?_,fun _ => ⟨F,rfl⟩⟩
  intro w
  change regret P (coord w) (signAt s w) (row (deploy d (firstShared P s)) ())≤_
  rw [deploy_bill _ _ _ _ hh,shared_orientation _ _ (word_valid s w)]
  exact endpoint_test P atZero atOne d true _ _ h₀.le h₁.le (coord_in w)

end Singleton

end Feedback

#print axioms Feedback.mesh_safe
#print axioms Feedback.mesh_apart
#print axioms Feedback.mesh_bill
#print axioms Feedback.quantize_lower
#print axioms Feedback.quant_decreases
#print axioms Feedback.first_cost
#print axioms Feedback.panel_price
#print axioms Feedback.minimum_rows
#print axioms Feedback.price_two
#print axioms Feedback.later_price
#print axioms Feedback.later_attained
#print axioms Feedback.earlier_exact
#print axioms Feedback.slot_step
#print axioms Feedback.bin_realized
#print axioms Feedback.bin_accuracy
#print axioms Feedback.earlier_attained
#print axioms Feedback.shape_lip
#print axioms Feedback.price_small
#print axioms Feedback.weighted_shape
#print axioms Feedback.residual_root
#print axioms Feedback.context_count
#print axioms Feedback.prelude_sign
#print axioms Feedback.prelude_bin
#print axioms Feedback.tile_spec
#print axioms Feedback.uniform_accuracy
#print axioms Feedback.uniform_attained
#print axioms Feedback.fixed_bias
#print axioms Feedback.focus_range
#print axioms Feedback.fixed_decomposition
#print axioms Feedback.fixed_reduction
#print axioms Feedback.fixed_limit
#print axioms Feedback.fixed_minimum
#print axioms Feedback.choose_method
#print axioms Feedback.two_lines
#print axioms Feedback.sparse_floor
#print axioms Feedback.sparse_exact
#print axioms Feedback.route_paid
#print axioms Feedback.same_hands
#print axioms Feedback.few_tags
#print axioms Feedback.three_rows
#print axioms Feedback.shared_cost
#print axioms Feedback.three_lines
#print axioms Feedback.three_floor
#print axioms Feedback.three_exact
#print axioms Feedback.atZero
#print axioms Feedback.atOne
#print axioms Feedback.enabled_end
#print axioms Feedback.one_min
#print axioms Feedback.flat_orientation
#print axioms Feedback.shared_orientation
#print axioms Feedback.singleton_attained
