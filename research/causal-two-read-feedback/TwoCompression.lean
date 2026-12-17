import TwoOnline

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section PressRank

/-- Compress a disconnected subset of equally spaced test points into a
contiguous run. This comparison never changes the set of controller rows. -/
def places (G : Finset ℕ) (i : ℕ) := (G.filter fun g => g< i).card

variable {N i j k : ℕ} {G : Finset ℕ}

theorem places_zero (G : Finset ℕ) : places G 0=0 := by simp [places]

theorem places_end (h : G⊆Finset.range N) : places G N=G.card := by
  unfold places
  rw [Finset.filter_eq_self.mpr fun _ hi => Finset.mem_range.mp (h hi)]

theorem places_cap (G : Finset ℕ) (i : ℕ) : places G i≤G.card :=
  Finset.card_filter_le _ _

theorem places_succ (G : Finset ℕ) (i : ℕ) :
    places G (i+1)=places G i+if i∈G then 1 else 0 := by
  unfold places
  split
  · rename_i hi
    have he : G.filter (fun g => g< i+1)=insert i (G.filter fun g => g< i) := by
      ext k
      simp only [Finset.mem_filter,Finset.mem_insert]
      by_cases h : k=i
      · simp [h,hi]
      simp [h,show (k< i+1 ↔ k< i) by omega]
    rw [he,Finset.card_insert_of_notMem (by simp)]
  rename_i hi
  have he : G.filter (fun g => g< i+1)=G.filter (fun g => g< i) := by
    ext k
    simp only [Finset.mem_filter]
    by_cases h : k=i
    · simp [h,hi]
    rw [show (k< i+1 ↔ k< i) by omega]
  rw [he,add_zero]

theorem places_interval (G : Finset ℕ) (h : i≤j) :
    places G i≤places G j ∧ places G j+i≤places G i+j := by
  induction h with
  | refl => exact ⟨le_rfl,le_rfl⟩
  | step _ ih =>
    rw [places_succ]
    split <;> omega

theorem places_dist (G : Finset ℕ) (i j : ℕ) :
    |(places G i:ℝ)-places G j|≤|(i:ℝ)-j| := by
  wlog h : i≤j generalizing i j
  · rw [abs_sub_comm,abs_sub_comm (i:ℝ)]
    exact this j i (le_of_not_ge h)
  obtain ⟨h₀,h₁⟩ := places_interval G h
  have hh : (places G j:ℝ)+i≤(places G i:ℝ)+j := by exact_mod_cast h₁
  have hu : (places G i:ℝ)≤places G j := by exact_mod_cast h₀
  have hf : (i:ℝ)≤j := by exact_mod_cast h
  rw [abs_of_nonpos (sub_nonpos.mpr hu),abs_of_nonpos (sub_nonpos.mpr hf)]
  linarith only [hh]

theorem places_hit (h : k<places G N) : ∃ j∈G,places G j=k := by
  induction N with
  | zero =>
    rw [places_zero] at h
    omega
  | succ N ih =>
    by_cases he : k<places G N
    · exact ih he
    rw [places_succ] at h
    split at h
    · exact ⟨N,by assumption,by omega⟩
    omega

end PressRank

section Compress

def node (N j : ℕ) := 2*(j:ℝ)/N-1

def gridAt (N : ℕ) (x : ℝ) := ⌊N*(x+1)/2⌋₊

def pressed (N : ℕ) (G : Finset ℕ) (x : ℝ) := node G.card (places G (gridAt N x))

variable {N i j : ℕ} {G : Finset ℕ} {s x : ℝ}

theorem node_scaled (hN : 0<N) (j : ℕ) :
    N*(node N j+1)=2*(j:ℝ) := by
  have hp : (0:ℝ)<N := by exact_mod_cast hN
  rw [node,sub_add_cancel,mul_div_cancel₀ _ hp.ne']

theorem node_safe (hN : 0<N) (hj : j≤N) : bounded (node N j) := by
  have hp : (0:ℝ)<N := by exact_mod_cast hN
  have he : (j:ℝ)≤N := by exact_mod_cast hj
  constructor <;> apply (mul_le_mul_iff_right₀ hp).mp <;>
    linarith only [node_scaled hN j,he,Nat.cast_nonneg (α:=ℝ) j]

theorem press_safe (hG : 0<G.card) (N : ℕ) (x : ℝ) : bounded (pressed N G x) :=
  node_safe hG (places_cap _ _)

theorem grid_offset (N : ℕ) (hx : bounded x) :
    |2*(gridAt N x:ℝ)-N*(x+1)|≤2 := by
  have he : 0≤x+1 := by linarith only [hx.1]
  have hh : 0≤(N:ℝ)*(x+1)/2 := by positivity
  unfold gridAt
  apply abs_le.mpr
  constructor <;> linarith only [Nat.floor_le hh,Nat.lt_floor_add_one ((N:ℝ)*(x+1)/2)]

theorem rank_choice (h : G⊆Finset.range N) (hG : 0<G.card) (hs : bounded s) :
    ∃ j∈G,|G.card*(s+1)-2*(places G j:ℝ)|≤2 := by
  let k:=min (gridAt G.card s) (G.card-1)
  have hk : k<G.card := lt_of_le_of_lt (min_le_right _ _) (by omega)
  obtain ⟨j,hj,hp⟩ := places_hit (G:=G) (N:=N) (by rw [places_end h];exact hk)
  refine ⟨j,hj,?_⟩
  rw [hp]
  by_cases he : gridAt G.card s≤G.card-1
  · rw [show k=gridAt G.card s from min_eq_left he,abs_sub_comm]
    exact grid_offset _ hs
  rw [show k=G.card-1 from min_eq_right (le_of_not_ge he),Nat.cast_sub hG,Nat.cast_one]
  have hu : (G.card:ℝ)≤gridAt G.card s := by
    exact_mod_cast (show G.card≤gridAt G.card s by omega)
  have hv := grid_offset G.card hs
  apply abs_le.mpr
  constructor <;> linarith only [hu,abs_le.mp hv,
    mul_le_mul_of_nonneg_left hs.2 (Nat.cast_nonneg (α:=ℝ) G.card)]

theorem rank_deviation (hN : 0<N) (hG : 0<G.card)
    (hj : |G.card*(s+1)-2*(places G j:ℝ)|≤2) (hx : bounded x) :
    |G.card*(s-pressed N G x)|≤|N*(node N j-x)|+4 := by
  have h₀ := node_scaled hG (places G (gridAt N x))
  have h₁ := node_scaled hN j
  have h₂ := places_dist G j (gridAt N x)
  have h₃ := grid_offset N hx
  have hh : |(j:ℝ)-gridAt N x|≤(|N*(node N j-x)|+2)/2 := by
    rw [abs_le]
    constructor <;> linarith only [h₁,abs_le.mp h₃,le_abs_self ((N:ℝ)*(node N j-x)),
      neg_le_abs ((N:ℝ)*(node N j-x))]
  unfold pressed
  apply abs_le.mpr
  constructor <;> linarith only [h₀,abs_le.mp hj,abs_le.mp (h₂.trans hh)]

end Compress

section PressLoss

variable {N j : ℕ} {G : Finset ℕ} {s x a b C : ℝ}

theorem error_upper (hm : G⊆Finset.range N) (h₀ : bounded s) (h₁ : bounded x) :
    |G.card*(s-x)|≤2*(N:ℝ) := by
  have hc : (G.card:ℝ)≤N := by exact_mod_cast (Finset.card_le_card hm).trans_eq (Finset.card_range _)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have h : |s-x|≤2 :=
    abs_le.mpr ⟨by linarith only [h₀.1,h₁.2],by linarith only [h₀.2,h₁.1]⟩
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) G.card),hc]

theorem press_error (hm : G⊆Finset.range N) (hG : 0<G.card) (hs : bounded s)
    (hj : j∈G) (he : |G.card*(s+1)-2*(places G j:ℝ)|≤2) (hx : bounded x) :
    (G.card:ℝ)^2*(s-pressed N G x)^2≤(N:ℝ)^2*(node N j-x)^2+16*N := by
  have hi:=Finset.mem_range.mp (hm hj)
  have hN : 0<N := by omega
  have hu := error_upper hm hs (press_safe hG N x)
  have hv := error_upper (G:=Finset.range N) (N:=N) (Finset.Subset.refl _)
    (node_safe hN hi.le) hx
  rw [Finset.card_range] at hv
  have hw := rank_deviation hN hG he hx
  let u:=(G.card:ℝ)*(s-pressed N G x)
  let v:=(N:ℝ)*(node N j-x)
  have hf : |u|^2-|v|^2≤16*N := by
    rw [sq_sub_sq]
    have hc : |u|+|v|≤4*N := by unfold u v;linarith only [hu,hv]
    have hd : |u|-|v|≤4 := by unfold u v;linarith only [hw]
    linarith only [mul_le_mul hd hc (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (by norm_num : (0:ℝ)≤4)]
  rw [sq_abs,sq_abs] at hf
  unfold u v at hf
  linarith only [hf]

def gridCost (N : ℕ) (C : ℝ) := (N:ℝ)^2*C+16*N

theorem press_pair (hm : G⊆Finset.range N) (hG : 0<G.card) (hs : bounded s)
    (hj : j∈G) (he : |G.card*(s+1)-2*(places G j:ℝ)|≤2) (ha : bounded a) (hb : bounded b)
    (hc : lens a b (node N j)≤C) :
    lens (pressed N G a) (pressed N G b) s≤gridCost N C/(G.card:ℝ)^2 := by
  rw [le_div_iff₀ (by positivity)]
  unfold lens at hc ⊢
  unfold gridCost
  linarith only [press_error hm hG hs hj he ha,press_error hm hG hs hj he hb,
    mul_le_mul_of_nonneg_left hc (sq_nonneg (N:ℝ))]

end PressLoss

section Reach

def reach (n : ℕ) := √(denom true n/2)

theorem reach_nonnegative (n : ℕ) : 0≤reach n := Real.sqrt_nonneg _

theorem reach_positive {n : ℕ} (h : 0<n) : 0<reach n :=
  Real.sqrt_pos.mpr (div_pos (denom_pos true h) (by norm_num))

theorem reach_sq (n : ℕ) : reach n^2=denom true n/2 :=
  Real.sq_sqrt (by simp only [denom,ite_true];positivity)

theorem floor_reach {n : ℕ} (h : 0<n) : floorCost true n*reach n^2=1 := by
  have hp := denom_pos true h
  rw [reach_sq,floorCost]
  field_simp

theorem dense_count {N d h : ℕ} {C : ℝ} (hC : 0≤C) (hd : 0<d) (hh : 0<h)
    (hc : floorCost true d≤gridCost N C/(h:ℝ)^2) :
    (h:ℝ)≤√(gridCost N C)*reach d := by
  have hp : 0≤gridCost N C := by unfold gridCost;positivity
  have hr := reach_positive hd
  rw [le_div_iff₀ (by positivity)] at hc
  rw [←sq_le_sq₀ (by positivity) (by positivity),mul_pow,Real.sq_sqrt hp]
  have hw := mul_le_mul_of_nonneg_right hc (sq_nonneg (reach d))
  linarith only [hw,congrArg (fun b : ℝ => b*(h:ℝ)^2) (floor_reach hd)]

def squeeze (A : Rack) (N : ℕ) (G : Finset ℕ) (hg : 0<G.card) : Rack where
  pts := A.pts.image (pressed N G)
  live := A.live.image _
  safe := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact press_safe hg _ _

def gridServed (A B : Rack) (N : ℕ) (G : Finset ℕ) (C : ℝ) :=
  ∀ j∈G, ∃ a∈A.pts, ∃ b∈B.pts,lens a b (node N j)≤C

variable {A B : Rack} {G : Finset ℕ} {d N : ℕ} {C : ℝ}

theorem compressed_sweep (h : G⊆Finset.range N) (hg : 0<G.card)
    (hc : gridServed A B N G C) :
    sweeps (squeeze A N G hg) (squeeze B N G hg) (gridCost N C/(G.card:ℝ)^2) := by
  intro s hs
  obtain ⟨j,hj,he⟩ := rank_choice h hg hs
  obtain ⟨a,ha,b,hb,hf⟩ := hc _ hj
  exact ⟨_,Finset.mem_image_of_mem _ ha,_,Finset.mem_image_of_mem _ hb,
    press_pair h hg hs hj he (A.safe _ ha) (B.safe _ hb) hf⟩

theorem grid_count (h : G⊆Finset.range N) (hC : 0≤C)
    (hc : gridServed A B N G C) (hd : slots true A B≤d) :
    (G.card:ℝ)≤√(gridCost N C)*reach d := by
  have hn := (slots_nonempty true A B).trans hd
  by_cases hg : 0<G.card
  · have he (A : Rack) : (squeeze A N G hg).size≤A.size := Finset.card_image_le
    have hw : slots true (squeeze A N G hg) (squeeze B N G hg)≤d :=
      (Nat.sub_le_sub_right (Nat.add_le_add (he A) (he B)) 1).trans hd
    exact dense_count hC hn hg (cover_floor hn (compressed_sweep h hg hc)
      (fun hf => (Bool.false_ne_true hf.symm).elim) hw)
  rw [Nat.eq_zero_of_le_zero (le_of_not_gt hg),Nat.cast_zero]
  exact mul_nonneg (Real.sqrt_nonneg _) (reach_nonnegative _)

end Reach

section BlockValue

variable {a b i n : ℕ}

theorem reach_one : reach 1=1 := by norm_num [reach,denom]

theorem reach_monotone (h : a≤b) : reach a≤reach b := by
  rcases h.eq_or_lt with he|he
  · rw [he]
  apply Real.sqrt_le_sqrt
  have ht : (a:ℝ)+1≤b := by exact_mod_cast he
  have hu : ((a%2:ℕ):ℝ)≤1 := by exact_mod_cast (show a%2≤1 by omega)
  simp only [denom,ite_true]
  nlinarith only [ht,hu,Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) (b%2)]

theorem root_two : (4:ℝ)/3<√2 ∧ √2<3/2 := by
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  exact (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)

theorem reach_norm (n : ℕ) : (√2*reach n)^2=(n:ℝ)^2+(n%2:ℕ) := by
  rw [mul_pow,Real.sq_sqrt (by norm_num),reach_sq]
  simp [denom]
  ring

theorem reach_low (n : ℕ) : (n:ℝ)≤√2*reach n := by
  rw [←sq_le_sq₀ (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (reach_nonnegative _)),
    reach_norm]
  exact le_add_of_nonneg_right (by positivity)

theorem reach_high (hn : 2≤n) : √2*reach n≤(n:ℝ)+1/6 := by
  rw [←sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (reach_nonnegative _)) (by positivity),
    reach_norm]
  by_cases he : n=2
  · subst n
    norm_num
  have hh : (3:ℝ)≤n := by exact_mod_cast (show 3≤n by omega)
  have hv : ((n%2:ℕ):ℝ)≤1 := by exact_mod_cast (show n%2≤1 by omega)
  linarith only [hh,hv]

theorem reach_join (ha : 0<a) (hb : 0<b) :
    reach a+reach b≤1+reach (a+b-1) := by
  by_cases h : a=1
  · subst a
    rw [reach_one,Nat.add_comm 1 b,Nat.add_sub_cancel]
  by_cases h' : b=1
  · subst b
    rw [reach_one,Nat.add_sub_cancel,add_comm]
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<√2)).mp
  have hl := reach_low (a+b-1)
  rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at hl
  linarith only [hl,reach_high (show 2≤a by omega),reach_high (show 2≤b by omega),root_two.1]

theorem reach_step (hn : 0<n) : reach (n+1)≤reach n+1 := by
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<√2)).mp
  have he := reach_high (show 2≤n+1 by omega)
  rw [Nat.cast_succ] at he
  linarith only [he,reach_low n,root_two.1]

theorem reach_skip (hn : 0<n) : reach n+1≤reach (n+2) := by
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<√2)).mp
  have he := reach_low (n+2)
  push_cast at he
  by_cases hh : n=1
  · subst n
    rw [reach_one]
    norm_num at he
    linarith only [he,root_two.2]
  linarith only [reach_high (show 2≤n by omega),he,root_two.2]

end BlockValue

section BlockOptimal

variable {m k r h n : ℕ}

theorem reach_add (hn : 0<n) (r : ℕ) : reach (n+r)≤reach n+(r:ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc,Nat.cast_succ,←add_assoc]
    exact (reach_step (by omega)).trans (add_le_add_left ih _)

theorem reach_double (hn : 0<n) (r : ℕ) : reach n+(r:ℝ)≤reach (n+2*r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.cast_succ,←add_assoc]
    exact (add_le_add_left ih _).trans (reach_skip (by omega))

def singles (m k : ℕ) := min (k-m-1) (m-1)
def remainder (m k : ℕ) := min (m-singles m k) (k-2*singles m k-1)
def spanCost (m k : ℕ) := (singles m k:ℝ)+reach (remainder m k)
def trade (m k : ℕ) := 1/spanCost m k^2

theorem split_optimal (hm : 0<m) (hk : 2≤k) :
    0<remainder m k ∧ singles m k+remainder m k≤m ∧
    2*singles m k+remainder m k+1≤k := by
  unfold remainder singles
  omega

theorem span_positive (hm : 0<m) (hk : 2≤k) : 0<spanCost m k :=
  add_pos_of_nonneg_of_pos (by positivity) (reach_positive (split_optimal hm hk).1)

theorem span_optimal (hh : 0<h) (hm : r+h≤m) (hk : 2*r+h+1≤k) :
    (r:ℝ)+reach h≤spanCost m k := by
  have hc := (split_optimal (show 0<m by omega) (show 2≤k by omega)).1
  unfold spanCost
  by_cases hr : r≤singles m k
  · have hd : h≤remainder m k+(singles m k-r) := by
      unfold remainder singles at *
      omega
    have hu := (reach_monotone hd).trans (reach_add hc _)
    rw [Nat.cast_sub hr] at hu
    linarith only [hu]
  · have hd : h+2*(r-singles m k)≤remainder m k := by
      unfold remainder singles at *
      omega
    have hu := (reach_double hh _).trans (reach_monotone hd)
    rw [Nat.cast_sub (by omega)] at hu
    linarith only [hu]

theorem trade_antitone (hh : 0<m) (hk : 2≤k) {m' k' : ℕ} (hm' : m≤m') (hk' : k≤k') :
    trade m' k'≤trade m k := by
  obtain ⟨hx,hy,hz⟩ := split_optimal hh hk
  apply one_div_le_one_div_of_le (pow_pos (span_positive hh hk) _)
  exact pow_le_pow_left₀ (span_positive hh hk).le
    (span_optimal hx (hy.trans hm') (hz.trans hk')) _

theorem trade_positive (hm : 0<m) (hk : 2≤k) : 0<trade m k :=
  one_div_pos.mpr (pow_pos (span_positive hm hk) _)

theorem trade_safe (hm : 0<m) (hk : 2≤k) : trade m k≤1 := by
  have hu := trade_antitone (show 0<1 by norm_num) (show 2≤2 by norm_num) hm hk
  norm_num [trade,spanCost,singles,remainder,reach_one] at hu ⊢
  exact hu

end BlockOptimal

section BlockGraph

variable {M K : Type} {S T : Finset M} {A : Chart M K}

open Classical in
def colors (A : Chart M K) (S : Finset M) (z : Bool) :=
  S.image (fun m => A.atSlot m z)

def footprint (A : Chart M K) (S : Finset M) :=
  (colors A S false).card+(colors A S true).card

theorem color_iff {j : K} {z : Bool} :
    j∈colors A S z ↔ ∃ m∈S, A.atSlot m z=j := by
  classical
  exact Finset.mem_image

theorem footprint_positive (h : S.Nonempty) (A : Chart M K) : 2≤footprint A S := by
  classical
  have hh (z) : 0<(colors A S z).card := Finset.card_pos.mpr (h.image _)
  exact Nat.add_le_add (hh false) (hh true)

theorem footprint_one (A : Chart M K) (m : M) : footprint A {m}=2 := by
  classical
  simp [footprint,colors]

theorem color_increment [DecidableEq M] {m : M} {z : Bool}
    (h : A.atSlot m z∈colors A S z) : footprint A (insert m S)≤footprint A S+1 := by
  classical
  have hh (r : Bool) : (colors A (insert m S) r).card≤(colors A S r).card+1 := by
    unfold colors
    rw [Finset.image_insert]
    exact Finset.card_insert_le _ _
  have he : colors A (insert m S) z=colors A S z := by
    unfold colors
    rw [Finset.image_insert]
    exact Finset.insert_eq_of_mem h
  unfold footprint
  cases z
  · rw [he]
    have := hh true
    omega
  rw [he]
  exact Nat.add_le_add_right (hh false) _ |>.trans (by omega)

open Classical in
theorem isolated_block (h : S.Nonempty) (A : Chart M K) :
    ∃ T⊆S, T.Nonempty ∧ footprint A T≤T.card+1 ∧
      footprint A T+footprint A (S \ T)=footprint A S := by
  classical
  let P := S.powerset.filter (fun T => T.Nonempty ∧ footprint A T≤T.card+1)
  have hi : P.Nonempty := by
    obtain ⟨m,hm⟩ := h
    exact ⟨{m},Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.singleton_subset_iff.mpr hm),Finset.singleton_nonempty m,by
        rw [footprint_one,Finset.card_singleton]⟩⟩
  obtain ⟨T,ht,hd⟩ := Finset.exists_max_image P Finset.card hi
  obtain ⟨hw,ha,hb⟩ := Finset.mem_filter.mp ht
  have hs := Finset.mem_powerset.mp hw
  refine ⟨T,hs,ha,hb,?_⟩
  have hj (z : Bool) : Disjoint (colors A T z) (colors A (S \ T) z) := by
    refine Finset.disjoint_left.mpr ?_
    intro j hu hv
    obtain ⟨m,hm,rfl⟩ := color_iff.mp hv
    obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hm
    have ha' := color_increment hu
    have hb' := Finset.card_insert_of_notMem hn
    have hc := hd (insert m T) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hm hs),Finset.insert_nonempty _ _,by omega⟩)
    omega
  have hem (z : Bool) :
      (colors A T z).card+(colors A (S \ T) z).card=(colors A S z).card := by
    rw [←Finset.card_union_of_disjoint (hj z)]
    unfold colors
    rw [←Finset.image_union,Finset.union_sdiff_of_subset hs]
  unfold footprint
  have ht₀ := hem false
  have ht₁ := hem true
  omega

end BlockGraph

section SamplePorts

variable {M K : Type} {S T : Finset M} {A : Chart M K} {N : ℕ} {C : ℝ}

open Classical in
def shades (A : Chart M K) (h : S.Nonempty) (z : Bool) : Rack where
  pts := (colors A S z).image A.value
  live := (h.image _).image _
  safe := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    exact A.safe _

theorem shades_le (A : Chart M K) (h : S.Nonempty) :
    slots true (shades A h false) (shades A h true)≤footprint A S-1 := by
  classical
  have he (z : Bool) : (shades A h z).size≤(colors A S z).card := Finset.card_image_le
  exact Nat.sub_le_sub_right (Nat.add_le_add (he false) (he true)) 1

theorem shades_mem (A : Chart M K) (h : S.Nonempty) (z : Bool) {m : M} (hm : m∈S) :
    A.rate m z∈(shades A h z).pts := by
  classical
  exact Finset.mem_image_of_mem _ (color_iff.mpr ⟨m,hm,rfl⟩)

open Classical in
def samples (N : ℕ) (f : ℕ → M) (S : Finset M) :=
  (Finset.range N).filter (fun j => f j∈S)

open Classical in
theorem sample_card (ht : T⊆S) (N : ℕ) (f : ℕ → M) :
    (samples N f T).card+(samples N f (S \ T)).card=(samples N f S).card := by
  classical
  have hd : Disjoint (samples N f T) (samples N f (S \ T)) :=
    Finset.disjoint_filter.mpr fun _ _ hx hy => (Finset.mem_sdiff.mp hy).2 hx
  rw [←Finset.card_union_of_disjoint hd]
  congr 1
  ext j
  simp only [samples,Finset.mem_union,Finset.mem_filter,Finset.mem_sdiff]
  have hx : f j∈T → f j∈S := @ht (f j)
  tauto

def giveColor (N : ℕ) (A : Chart M K) (f : ℕ → M) (C : ℝ) :=
  ∀ j∈Finset.range N, lens (A.rate (f j) false) (A.rate (f j) true) (node N j)≤C

theorem sample_bound {f : ℕ → M} (h : S.Nonempty) (hs : giveColor N A f C) (hc : 0≤C) :
    ((samples N f S).card:ℝ)≤√(gridCost N C)*reach (footprint A S-1) := by
  classical
  apply grid_count (Finset.filter_subset _ _) hc _ (shades_le A h)
  intro j hj
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hj
  exact ⟨_,shades_mem A h false hb,_,shades_mem A h true hb,hs _ ha⟩

end SamplePorts

section SampleTotal

variable {M K : Type} {S : Finset M} {A : Chart M K} {N : ℕ} {C : ℝ}

theorem sample_total {f : ℕ → M} (h : S.Nonempty) (hs : giveColor N A f C) (hc : 0≤C) :
    ∃ r d : ℕ, 0<d ∧ r+d≤S.card ∧ 2*r+d+1≤footprint A S ∧
      ((samples N f S).card:ℝ)≤√(gridCost N C)*((r:ℝ)+reach d) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨T,ht,ha,hb,hd⟩ := isolated_block h A
    have he := footprint_positive ha A
    have hu := sample_bound ha hs hc
    by_cases hT : T=S
    · subst T
      refine ⟨0,footprint A S-1,by omega,by omega,by omega,?_⟩
      simpa using hu
    have hn : (S \ T).Nonempty := by
      by_contra hf
      exact hT (Finset.Subset.antisymm ht (by
        intro m hm
        by_contra hj
        exact hf ⟨_,Finset.mem_sdiff.mpr ⟨hm,hj⟩⟩))
    obtain ⟨r,d,hr,hi,hj,hk⟩ := ih _ (Finset.sdiff_ssubset ht ha) hn
    have hc' := Finset.card_sdiff_add_card_eq_card ht
    refine ⟨r+1,(footprint A T-1)+d-1,by omega,by omega,by omega,?_⟩
    rw [←sample_card ht, Nat.cast_add,Nat.cast_succ]
    have hi' := reach_join (show 0<footprint A T-1 by omega) hr
    refine (add_le_add hu hk).trans ?_
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [hi']) (Real.sqrt_nonneg _)

theorem sample_span {f : ℕ → M} (h : S.Nonempty) (hs : giveColor N A f C) (hc : 0≤C)
    (hf : ∀ j∈Finset.range N, f j∈S) :
    (N:ℝ)≤√(gridCost N C)*spanCost S.card (footprint A S) := by
  classical
  obtain ⟨_,_,hr,hi,hj,hk⟩ := sample_total h hs hc
  have he : samples N f S=Finset.range N := Finset.filter_true_of_mem hf
  rw [he,Finset.card_range] at hk
  exact hk.trans (mul_le_mul_of_nonneg_left (span_optimal hr hi hj) (Real.sqrt_nonneg _))

end SampleTotal

section GridLimit

variable {C : ℝ} {m k : ℕ} {M K : Type} {A : Chart M K} {I : Panel M} {s e : Bool}

theorem sample_limit (hm : 0<m) (hk : 2≤k) (hc : 0≤C)
    (h : ∀ N : ℕ, 0<N → (N:ℝ)≤√(gridCost N C)*spanCost m k) : trade m k≤C := by
  have hp := span_positive hm hk
  rw [trade,div_le_iff₀ (by positivity)]
  by_contra! h'
  have hd : 0<1-C*spanCost m k^2 := by linarith only [h']
  obtain ⟨N,hN⟩ := exists_nat_gt (16*spanCost m k^2/(1-C*spanCost m k^2))
  have hN' : 0<(N:ℝ) := lt_trans (by positivity) hN
  have hz : 0≤gridCost N C := by unfold gridCost;positivity
  have he := (sq_le_sq₀ hN'.le (by positivity)).mpr (h N (by exact_mod_cast hN'))
  rw [mul_pow,Real.sq_sqrt hz,gridCost] at he
  rw [div_lt_iff₀ hd] at hN
  linarith only [he,mul_lt_mul_of_pos_left hN hN']

variable [Fintype M]

theorem sample_select (h : spans I s) (hp : priced I A C) (he : enabled s e) (N : ℕ)
    (hN : 0<N) :
    ∃ f : ℕ → M, giveColor N A f C ∧ ∀ j∈Finset.range N,f j∈rows I e := by
  classical
  obtain ⟨m₀,_⟩ := rows_live h he
  let _ : Nonempty M := ⟨m₀⟩
  have hh (j : ℕ) (hj : j∈Finset.range N) : ∃ m,
      lens (A.rate m false) (A.rate m true) (node N j)≤C ∧ m∈rows I e := by
    obtain ⟨x,hx,hq⟩ := ripple_onto (node_safe hN (Finset.mem_range.mp hj).le)
    obtain ⟨m,hm⟩ := h _ he _ hx
    rw [←hq]
    exact ⟨m,interval_fee hp hm,in_row.mpr hm.1⟩
  choose! f hf hg using hh
  exact ⟨f,hf,hg⟩

theorem graph_price (h : spans I s) (hp : priced I A C) (he : enabled s e) :
    0<(rows I e).card ∧ 2≤ticketsUsed I A e ∧ trade (rows I e).card (ticketsUsed I A e)≤C := by
  have hm := rows_live h he
  have hk : 2≤ticketsUsed I A e := footprint_positive hm A
  obtain ⟨m,hq⟩ := h _ he 0 ⟨le_rfl, by norm_num⟩
  have hc : 0≤C := le_trans (by unfold Chart.fee lens;positivity) (interval_fee hp hq)
  refine ⟨Finset.card_pos.mpr hm,hk,sample_limit (Finset.card_pos.mpr hm) hk hc ?_⟩
  intro N hN
  obtain ⟨f,hf,hg⟩ := sample_select h hp he N hN
  exact sample_span hm hf hc hg

end GridLimit

end Feedback

#print axioms Feedback.places_zero
#print axioms Feedback.places_end
#print axioms Feedback.places_cap
#print axioms Feedback.places_succ
#print axioms Feedback.places_interval
#print axioms Feedback.places_dist
#print axioms Feedback.places_hit
#print axioms Feedback.node_scaled
#print axioms Feedback.node_safe
#print axioms Feedback.press_safe
#print axioms Feedback.grid_offset
#print axioms Feedback.rank_choice
#print axioms Feedback.rank_deviation
#print axioms Feedback.error_upper
#print axioms Feedback.press_error
#print axioms Feedback.press_pair
#print axioms Feedback.reach_nonnegative
#print axioms Feedback.reach_positive
#print axioms Feedback.reach_sq
#print axioms Feedback.floor_reach
#print axioms Feedback.dense_count
#print axioms Feedback.compressed_sweep
#print axioms Feedback.grid_count
#print axioms Feedback.reach_one
#print axioms Feedback.reach_monotone
#print axioms Feedback.root_two
#print axioms Feedback.reach_norm
#print axioms Feedback.reach_low
#print axioms Feedback.reach_high
#print axioms Feedback.reach_join
#print axioms Feedback.reach_step
#print axioms Feedback.reach_skip
#print axioms Feedback.reach_add
#print axioms Feedback.reach_double
#print axioms Feedback.split_optimal
#print axioms Feedback.span_positive
#print axioms Feedback.span_optimal
#print axioms Feedback.trade_antitone
#print axioms Feedback.trade_positive
#print axioms Feedback.trade_safe
#print axioms Feedback.color_iff
#print axioms Feedback.footprint_positive
#print axioms Feedback.footprint_one
#print axioms Feedback.color_increment
#print axioms Feedback.isolated_block
#print axioms Feedback.shades_le
#print axioms Feedback.shades_mem
#print axioms Feedback.sample_card
#print axioms Feedback.sample_bound
#print axioms Feedback.sample_total
#print axioms Feedback.sample_span
#print axioms Feedback.sample_limit
#print axioms Feedback.sample_select
#print axioms Feedback.graph_price
