import TwoCurvedMetric

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section RailCap

variable {m n k i j a b : ℕ} {R V U X Y Z h g t r : ℝ}

def railCap (n : ℕ) := √(2*((n:ℝ)^2+(n%2:ℕ)))

theorem rail_sq (n : ℕ) : railCap n^2=2*((n:ℝ)^2+(n%2:ℕ)) :=
  sq_sqrt (by positivity)

theorem rail_nn (n : ℕ) : 0≤railCap n := Real.sqrt_nonneg _

theorem rail_low (n : ℕ) : √2*n≤railCap n := by
  rw [←sq_le_sq₀ (by positivity) (rail_nn _),mul_pow,sq_sqrt (by norm_num),rail_sq]
  linarith only [Nat.cast_nonneg (α:=ℝ) (n%2)]

theorem rail_pos (hn : 0<n) : 0<railCap n :=
  (show 0<√2*(n:ℝ) by positivity).trans_le (rail_low n)

theorem rail_one : railCap 1=2 := by
  rw [←sq_eq_sq₀ (rail_nn _) (by norm_num : (0:ℝ)≤2),rail_sq]
  norm_num

theorem rail_even (m : ℕ) : railCap (2*m)=√2*(2*m) := by
  rw [←sq_eq_sq₀ (rail_nn _) (by positivity),rail_sq,mul_pow,sq_sqrt (by norm_num)]
  norm_num [Nat.mul_mod]

theorem rail_ceiling (n : ℕ) : railCap n≤2*n := by
  rw [←sq_le_sq₀ (rail_nn _) (by positivity),rail_sq]
  have h : ((n%2:ℕ):ℝ)≤(n:ℝ)^2 := by
    exact_mod_cast (show n%2≤n^2 from (Nat.mod_le _ _).trans (Nat.le_self_pow (by decide) _))
  linarith only [h]

theorem rail_premium (hn : 2≤n) : railCap n≤√2*n+1/4 := by
  rcases hn.eq_or_lt with he|hh
  · subst n
    have ht := rail_even 1
    norm_num at ht ⊢
    linarith only [ht]
  have hm : (3:ℝ)≤n := by exact_mod_cast hh
  have hp : (4:ℝ)/3≤√2 := by
    rw [←sq_le_sq₀ (by norm_num) (by positivity),sq_sqrt (by norm_num)]
    norm_num
  have hu : ((n%2:ℕ):ℝ)≤1 := by exact_mod_cast (by omega : n%2≤1)
  rw [←sq_le_sq₀ (rail_nn _) (by positivity),rail_sq,add_sq,mul_pow,sq_sqrt (by norm_num)]
  linarith only [hu,mul_le_mul hp hm (by norm_num) (by positivity)]

theorem rail_join (hm : 0<m) (hn : 0<n) :
    railCap m+railCap n≤2+railCap (m+n-1) := by
  by_cases h : m=1
  · rw [h,rail_one,show 1+n-1=n by omega]
  by_cases g : n=1
  · rw [g,rail_one,add_comm (railCap m),Nat.add_sub_cancel]
  have hh : ((m+n-1:ℕ):ℝ)=m+n-1 := by rw [Nat.cast_sub (by omega)];push_cast;rfl
  have hp : √2≤(3:ℝ)/2 := by
    rw [←sq_le_sq₀ (by positivity) (by norm_num),sq_sqrt (by norm_num)]
    norm_num
  have hu := rail_low (m+n-1)
  rw [hh] at hu
  linarith only [hp,hu,rail_premium (by omega : 2≤m),rail_premium (by omega : 2≤n)]

end RailCap

section RailMore

variable {m n k i j a b : ℕ} {R V U X Y Z h g t r : ℝ}

theorem rail_inc (n : ℕ) : railCap n≤railCap (n+1) := by
  rw [←sq_le_sq₀ (rail_nn _) (rail_nn _),rail_sq,rail_sq,Nat.cast_add,Nat.cast_one]
  have h : ((n%2:ℕ):ℝ)≤1 := by exact_mod_cast (by omega : n%2≤1)
  linarith only [h,Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) ((n+1)%2)]

theorem rail_mono : Monotone railCap := monotone_nat_of_le_succ rail_inc

theorem rail_one_more (n : ℕ) : railCap (n+1)≤2+railCap n := by
  have h : (((n+1)%2:ℕ):ℝ)≤1 := by exact_mod_cast (by omega : (n+1)%2≤1)
  have hq : (1:ℝ)≤√2 := by
    rw [←sq_le_sq₀ zero_le_one (by positivity),sq_sqrt (by norm_num)]
    norm_num
  have ht := (le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) n) hq).trans (rail_low _)
  rw [←sq_le_sq₀ (rail_nn _) (add_nonneg (by norm_num) (rail_nn _)),
    rail_sq,add_sq (2:ℝ),rail_sq,Nat.cast_add,Nat.cast_one]
  linarith only [h,ht,Nat.cast_nonneg (α:=ℝ) (n%2)]

theorem rail_two_more (n : ℕ) : 2+railCap n≤railCap (n+2) := by
  rw [←sq_le_sq₀ (add_nonneg (by norm_num) (rail_nn _)) (rail_nn _),add_sq,
    rail_sq,rail_sq,show (n+2)%2=n%2 by omega]
  push_cast
  linarith only [rail_ceiling n]

theorem rail_bonus (n t : ℕ) : railCap (n+t)≤2*t+railCap n := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := rail_one_more (n+t)
    rw [←Nat.add_assoc,Nat.cast_succ]
    linarith only [h,ih]

theorem rail_pair_bonus (n t : ℕ) : 2*t+railCap n≤railCap (n+2*t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := rail_two_more (n+2*t)
    rw [show n+2*(t+1)=n+2*t+2 by omega,Nat.cast_succ]
    linarith only [h,ih]

def railSingles (m k : ℕ) := min (m-1) (k-m-1)

def railRun (m k : ℕ) := min (m-railSingles m k) (k-2*railSingles m k-1)

def jointCap (m k : ℕ) := 2*railSingles m k+railCap (railRun m k)

def railOK (m k i n : ℕ) := 0<n ∧ i+n≤m ∧ 2*i+n+1≤k

theorem rail_choice (hm : 0<m) (hk : 2≤k) : railOK m k (railSingles m k) (railRun m k) := by
  unfold railOK railRun railSingles
  omega

theorem best_run (h : railOK m k i n) : 2*(i:ℝ)+railCap n≤jointCap m k := by
  unfold railOK at h
  let t := railSingles m k
  let p := railRun m k
  change _≤2*(t:ℝ)+railCap p
  by_cases hi : i≤t
  · have hh : n≤p+(t-i) := by
      unfold p t railRun railSingles at *
      omega
    have hv := (rail_mono hh).trans (rail_bonus p (t-i))
    rw [Nat.cast_sub hi] at hv
    linarith only [hv]
  have hh : n+2*(i-t)≤p := by
    unfold p t railRun railSingles at *
    omega
  have hv := (rail_pair_bonus n (i-t)).trans (rail_mono hh)
  rw [Nat.cast_sub (by omega : t≤ i)] at hv
  linarith only [hv]

end RailMore

section JointCap

variable {m n k i j a b : ℕ} {R V U X Y Z h g t r : ℝ}

theorem joint_pos (hm : 0<m) (hk : 2≤k) : 0<jointCap m k :=
  add_pos_of_nonneg_of_pos (by positivity) (rail_pos (rail_choice hm hk).1)

theorem joint_le (hm : 0<m) (hk : 2≤k) (hi : m≤ i) (hj : k≤j) :
    jointCap m k≤jointCap i j := by
  have hu := rail_choice hm hk
  exact best_run ⟨hu.1,hu.2.1.trans hi,hu.2.2.trans hj⟩

theorem joint_pair (hi : 0< i) (hj : 2≤j) (ha : 0<a) (hb : 2≤b) :
    jointCap i j+jointCap a b≤jointCap (i+a) (j+b) := by
  let t := railSingles i j
  let u := railSingles a b
  let p := railRun i j
  let q := railRun a b
  have hp : railOK i j t p := rail_choice hi hj
  have hq : railOK a b u q := rail_choice ha hb
  have hh : railOK (i+a) (j+b) (t+u+1) (p+q-1) := by
    unfold railOK at *
    omega
  have hv := best_run hh
  push_cast at hv
  change 2*(t:ℝ)+railCap p+(2*(u:ℝ)+railCap q)≤_
  linarith only [hv,rail_join hp.1 hq.1]

theorem joint_full (hm : 0<m) (hk : 2*m≤k) : jointCap m k=2*m := by
  have ht : railSingles m k=m-1 := by unfold railSingles;omega
  have hp : railRun m k=1 := by unfold railRun;rw [ht];omega
  rw [jointCap,hp,ht,rail_one,Nat.cast_sub hm,Nat.cast_one]
  ring

theorem joint_thin (hk : 2≤k) (hm : k≤m+1) : jointCap m k=railCap (k-1) := by
  have ht : railSingles m k=0 := by unfold railSingles;omega
  have hp : railRun m k=k-1 := by unfold railRun;rw [ht];omega
  rw [jointCap,hp,ht]
  simp

theorem joint_mix (hm : m+1≤k) (hk : k≤2*m) :
    jointCap m k=2*((k-m-1:ℕ):ℝ)+railCap (2*m-k+1) := by
  have ht : railSingles m k=k-m-1 := by unfold railSingles;omega
  have hp : railRun m k=2*m-k+1 := by unfold railRun;rw [ht];omega
  rw [jointCap,hp,ht]

theorem joint_split (hm : 2≤m) :
    jointCap m (2*m-1)=2*((m:ℝ)-2)+2*√2 := by
  rw [joint_mix (by omega : m+1≤2*m-1) (by omega),
    show 2*m-1-m-1=m-2 by omega,show 2*m-(2*m-1)+1=2*1 by omega,
    rail_even,Nat.cast_sub hm]
  push_cast
  ring

end JointCap

section JointEdges

variable {m n k i j a b : ℕ} {R V U X Y Z h g t r : ℝ}
variable {p : ℕ → ℝ}

def adjacentGap (p : ℕ → ℝ) (i : ℕ) := p (i+1)-p i

structure RailLimit (p : ℕ → ℝ) (n : ℕ) (V R : ℝ) : Prop where
  left : p 0^2+p 1^2≤2*R^2
  right : ∀ i,i+1=n → (V-p i)^2+(V-p (i+1))^2≤2*R^2
  between : ∀ i,i+2≤n → adjacentGap p i^2+adjacentGap p (i+1)^2≤4*R^2

theorem step_square {x y : ℝ} (hr : 0≤R)
    (hh : x^2+y^2≤4*R^2) : x+y≤2*(R*√2) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt (by norm_num)]
  linarith only [sq_nonneg (x-y),hh]

theorem even_prefix (hr : 0≤R) (hi : RailLimit p n V R) (h : 2*m+1≤n) :
    p (2*m+1)≤(2*(m:ℝ)+1)*(R*√2) := by
  induction m with
  | zero =>
    have hu : p 1≤R*√2 := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,sq_sqrt (by norm_num)]
      linarith only [hi.left,sq_nonneg (p 0)]
    simpa using hu
  | succ m ih =>
    have hh := step_square hr (hi.between (2*m+1) (by omega))
    unfold adjacentGap at hh
    rw [show 2*(m+1)+1=2*m+1+1+1 by omega,Nat.cast_succ]
    linarith only [ih (by omega),hh]

theorem even_rail (hr : 0≤R) (hi : RailLimit p (2*m) V R) (hm : 0<m) :
    V≤R*railCap (2*m) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hu := hi.right (2*j+1) (by omega)
  have hh : V-p (2*j+1)≤R*√2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by norm_num)]
    linarith only [hu,sq_nonneg (V-p (2*j+1+1))]
  rw [rail_even,Nat.cast_succ]
  linarith only [hh,even_prefix (m:=j) hr hi (by omega)]

theorem one_rail (hr : 0≤R) (hi : RailLimit p 1 V R) : V≤R*railCap 1 := by
  rw [rail_one]
  apply le_of_sq_le_sq _ (by positivity)
  have he := hi.right 0 rfl
  change (V-p 0)^2+(V-p 1)^2≤_ at he
  linarith only [hi.left,he,sq_nonneg (V-2*p 0),sq_nonneg (V-2*p 1)]

theorem odd_cap (m : ℕ) : railCap (2*m+1)^2=4*(((m:ℝ)+1)^2+(m:ℝ)^2) := by
  rw [rail_sq,show (2*m+1)%2=1 by omega]
  push_cast
  ring

theorem odd_pair (m : ℕ) (hr : 0≤R) (hh : X^2+Y^2≤4*R^2) :
    ((m:ℝ)+1)*X+m*Y≤R*railCap (2*m+1) := by
  apply le_of_sq_le_sq _ (mul_nonneg hr (rail_nn _))
  rw [mul_pow R,odd_cap]
  have he := mul_le_mul_of_nonneg_left hh
    (add_nonneg (sq_nonneg ((m:ℝ)+1)) (sq_nonneg (m:ℝ)))
  linarith only [he,sq_nonneg (((m:ℝ)+1)*Y-m*X)]

end JointEdges

section OddEdges

variable {m n k i j a b : ℕ} {R V U X Y Z h g t r : ℝ}
variable {p : ℕ → ℝ}

theorem odd_first (hr : 0≤R) (hi : RailLimit p (2*m+1) V R) (hm : 0<m) :
    2*(m:ℝ)*p 1+adjacentGap p 1≤R*railCap (2*m+1) := by
  have h₁ := odd_pair (X:=p 0+p 1) (Y:=p 1-p 0) m hr (by linarith only [hi.left])
  have h₂ := odd_pair (X:=adjacentGap p 1) (Y:=p 1-p 0) m hr
    (by rw [add_comm];exact hi.between 0 (by omega))
  apply le_of_mul_le_mul_left _ (show 0<(m:ℝ)+1 by positivity)
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) m),h₂]

theorem odd_extend {M T C a b c d : ℝ} (hm : 0≤M) (ht : 0≤T) (he : T≤2*M)
    (ha : (M+1)*(b-a)+M*(c-b)≤C) (hb : (M+1)*(d-c)+M*(c-b)≤C)
    (hh : 2*M*a+T*(b-a)≤T*C) :
    2*M*c+(T+2)*(d-c)≤(T+2)*C := by
  have hl := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr he)
  have hr := mul_le_mul_of_nonneg_left hb (show 0≤T+2 by linarith only [ht])
  have hu := mul_le_mul_of_nonneg_left hh (show 0≤M+1 by linarith only [hm])
  apply le_of_mul_le_mul_left _ (show 0<M+1 by linarith only [hm])
  linarith only [hl,hr,hu]

theorem odd_prefix (hr : 0≤R) (hi : RailLimit p (2*m+1) V R) (hj : j<m) :
    2*(m:ℝ)*p (2*j+1)+(2*(j:ℝ)+1)*adjacentGap p (2*j+1)≤
      (2*(j:ℝ)+1)*(R*railCap (2*m+1)) := by
  induction j with
  | zero => simpa using odd_first hr hi hj
  | succ j ih =>
    let i := 2*j+1
    have h₁ := odd_pair m hr (hi.between i (by unfold i;omega))
    have h₂ := odd_pair (X:=adjacentGap p (i+1+1)) (Y:=adjacentGap p (i+1)) m hr
      (by rw [add_comm];exact hi.between (i+1) (by unfold i;omega))
    have he : 2*(j:ℝ)+1≤2*m := by exact_mod_cast (by omega : 2*j+1≤2*m)
    rw [Nat.cast_succ,show 2*((j:ℝ)+1)+1=2*j+1+2 by ring,show 2*(j+1)+1=i+1+1 by unfold i;omega]
    exact odd_extend (Nat.cast_nonneg _) (by positivity) he h₁ h₂ (ih (by omega))

theorem odd_last {M C a b c : ℝ} (hm : 0<M)
    (ha : (M+1)*(b-a)+M*(c-b)≤C) (hb : (M+1)*(2*V-b-c)+M*(c-b)≤C)
    (hh : 2*M*a+(2*M-1)*(b-a)≤(2*M-1)*C) : V≤C := by
  have hr := mul_le_mul_of_nonneg_left hb hm.le
  have hu := mul_le_mul_of_nonneg_left hh (show 0≤M+1 by linarith only [hm])
  apply le_of_mul_le_mul_left _ (show 0<2*M*(M+1) by positivity)
  linarith only [ha,hr,hu]

theorem odd_rail (hr : 0≤R) (hi : RailLimit p (2*m+1) V R) :
    V≤R*railCap (2*m+1) := by
  cases m with
  | zero => exact one_rail hr hi
  | succ j =>
    let a := 2*j+1
    let m := j+1
    have h₁ := odd_pair m hr (hi.between a (by unfold a;omega))
    have h₂ := odd_pair (X:=2*V-p (a+1)-p (a+1+1)) (Y:=p (a+1+1)-p (a+1)) m hr
      (by linarith only [hi.right (a+1) (by unfold a;omega)])
    have hh := odd_prefix hr hi (Nat.lt_succ_self j)
    rw [show 2*(j:ℝ)+1=2*(m:ℝ)-1 by unfold m;push_cast;ring] at hh
    exact odd_last (show 0<(m:ℝ) by unfold m;positivity) h₁ h₂ hh

theorem rail_width (hr : 0≤R) (hi : RailLimit p n V R) (hn : 0<n) :
    V≤R*railCap n := by
  rcases (show (∃ m,n=2*m) ∨ (∃ m,n=2*m+1) from
    if he : n%2=0 then Or.inl ⟨n/2,by omega⟩ else Or.inr ⟨n/2,by omega⟩) with ⟨m,rfl⟩|⟨m,rfl⟩
  · exact even_rail hr hi (by omega)
  exact odd_rail hr hi

end OddEdges

section SortedRail

variable {m n k i j a b : ℕ} {R V U X Y Z h g t r : ℝ}
variable {p : ℕ → ℝ}

def pairsCover {A : Type} (u : A → ℝ) (V R : ℝ) :=
  ∀ x∈Set.Icc 0 V,∃ i j,i≠j ∧ (x-u i)^2+(x-u j)^2≤2*R^2

structure SortedPairs (p : ℕ → ℝ) (n : ℕ) (V R : ℝ) : Prop where
  ascending : Monotone p
  inside : ∀ i,p i∈Set.Icc 0 V
  covers : ∀ x∈Set.Icc 0 V,∃ i j,i<j ∧ j≤n ∧ (x-p i)^2+(x-p j)^2≤2*R^2

theorem sort_spots {A : Type} [Fintype A] (u : A → ℝ) :
    ∃ v : Fin (Fintype.card A) ≃ A,Monotone (fun j => u (v j)) := by
  let f (l : A) := toLex (u l,Fintype.equivFin A l)
  have hf : Function.Injective f := by
    intro a b h
    apply (Fintype.equivFin A).injective
    exact congrArg (fun p => (ofLex p).2) h
  let _ : LinearOrder A := LinearOrder.lift' f hf
  let h := Finset.orderIsoOfFin (Finset.univ : Finset A) (Finset.card_univ)
  let e : ↥(Finset.univ : Finset A) ≃ A :=
    ⟨Subtype.val,fun a => ⟨a,Finset.mem_univ a⟩,fun _ => rfl,fun _ => rfl⟩
  let v := h.toEquiv.trans e
  refine ⟨v,?_⟩
  intro i j hij
  have he : f (v i)≤f (v j) := h.monotone hij
  rcases Prod.Lex.le_iff.mp he with hh|hh
  · exact hh.le
  exact hh.1.le

theorem pairs_ordered {A : Type} [Fintype A] {u : A → ℝ}
    (hu : ∀ a,u a∈Set.Icc 0 V) (hh : pairsCover u V R)
    (hc : Fintype.card A=n+1) : ∃ p,SortedPairs p n V R := by
  obtain ⟨v,hv⟩ := sort_spots u
  let p (i : ℕ) := if h : i<Fintype.card A then u (v ⟨i,h⟩) else V
  have hp (i) : p i∈Set.Icc 0 V := by
    have hk := hu (v ⟨0,by omega⟩)
    unfold p
    split
    · exact hu _
    exact ⟨hk.1.trans hk.2,le_rfl⟩
  refine ⟨p,?_,hp,fun x hx => ?_⟩
  · intro i j hij
    by_cases h : j<Fintype.card A
    · change p i≤p j
      unfold p
      rw [dite_eq_left (hij.trans_lt h),dite_eq_left h]
      exact hv hij
    have he : p j=V := by unfold p;rw [dite_eq_right h]
    rw [he]
    exact (hp i).2
  obtain ⟨a,b,hn,he⟩ := hh x hx
  have hq (c : A) : p (v.symm c).val=u c := by
    unfold p
    rw [dite_eq_left (v.symm c).isLt]
    exact congrArg u (v.apply_symm_apply _)
  rw [←hq a,←hq b] at he
  have hd : (v.symm a).val≠(v.symm b).val :=
    fun h => hn (v.symm.injective (Fin.ext h))
  rcases hd.lt_or_gt with h|h
  · exact ⟨_,_,h,by omega,he⟩
  exact ⟨_,_,h,by omega,(add_comm _ _).trans_le he⟩

theorem order_limits (h : SortedPairs p n V R) :
    p 0^2+p 1^2≤2*R^2 ∧ ∀ i,i+1=n → (V-p i)^2+(V-p (i+1))^2≤2*R^2 := by
  have hv := (h.inside 0).1.trans (h.inside 0).2
  constructor
  · obtain ⟨a,b,ha,_,he⟩ := h.covers 0 ⟨le_rfl,hv⟩
    rw [zero_sub,zero_sub,neg_sq,neg_sq] at he
    exact (add_le_add (pow_le_pow_left₀ (h.inside 0).1 (h.ascending (Nat.zero_le a)) _)
      (pow_le_pow_left₀ (h.inside 1).1 (h.ascending (by omega : 1≤b)) _)).trans he
  intro i hn
  obtain ⟨a,b,ha,hb,he⟩ := h.covers V ⟨hv,le_rfl⟩
  exact (add_le_add (pow_le_pow_left₀ (sub_nonneg.mpr (h.inside i).2)
      (sub_le_sub_left (h.ascending (by omega : a≤ i)) V) _)
    (pow_le_pow_left₀ (sub_nonneg.mpr (h.inside (i+1)).2)
      (sub_le_sub_left (h.ascending (by omega : b≤ i+1)) V) _)).trans he

end SortedRail

section JointSeam

variable {m n k i j a b : ℕ} {R V U X Y Z h g t r : ℝ}
variable {p : ℕ → ℝ}

theorem seam_partner (ha : Monotone p) (he : 2*X=p i+p (i+2))
    (hh : j≠i+1) : (X-p i)^2≤(X-p j)^2 := by
  rcases hh.lt_or_gt with h|h
  · have hu := ha (show j≤ i by omega)
    have hv := ha (show i≤ i+2 by omega)
    exact pow_le_pow_left₀ (by linarith only [he,hv]) (by linarith only [hu]) _
  have hu := ha (show i+2≤j by omega)
  have hv := ha (show i≤ i+2 by omega)
  rw [sub_sq_comm X (p j)]
  exact pow_le_pow_left₀ (by linarith only [he,hv]) (by linarith only [he,hu]) _

theorem seam_inner (ha : Monotone p) (he : 2*X=p i+p (i+2)) (j : ℕ) :
    (X-p (i+1))^2≤(X-p j)^2 := by
  by_cases h : j=i+1
  · rw [h]
  apply le_trans _ (seam_partner ha he h)
  have hu := ha (show i≤ i+1 by omega)
  have hv := ha (show i+1≤ i+2 by omega)
  rw [sq_le_sq,abs_of_nonneg (show 0≤X-p i by linarith only [he,hu,hv])]
  exact abs_le.mpr ⟨by linarith only [he,hv],by linarith only [hu]⟩

theorem seam_bound (h : SortedPairs p n V R) (_hi : i+2≤n) :
    adjacentGap p i^2+adjacentGap p (i+1)^2≤4*R^2 := by
  let x := (p i+p (i+2))/2
  have he : 2*x=p i+p (i+2) := by unfold x;ring
  have hx : x∈Set.Icc 0 V :=
    ⟨by linarith only [he,(h.inside i).1,(h.inside (i+2)).1],
      by linarith only [he,(h.inside i).2,(h.inside (i+2)).2]⟩
  obtain ⟨a,b,ha,_,hq⟩ := h.covers x hx
  have hh : (x-p i)^2+(x-p (i+1))^2≤2*R^2 := by
    by_cases hu : a=i+1
    · rw [add_comm]
      exact (add_le_add (seam_inner h.ascending he a)
        (seam_partner h.ascending he (by omega : b≠i+1))).trans hq
    exact (add_le_add (seam_partner h.ascending he hu) (seam_inner h.ascending he b)).trans hq
  unfold x at hh
  unfold adjacentGap
  linarith only [hh]

theorem rail_pair_bound {A : Type} [Fintype A] {u : A → ℝ}
    (hr : 0≤R) (hu : ∀ a,u a∈Set.Icc 0 V) (hh : pairsCover u V R)
    (ha : 2≤Fintype.card A) : V≤R*railCap (Fintype.card A-1) := by
  obtain ⟨p,hp⟩ := pairs_ordered hu hh (n:=Fintype.card A-1) (by omega)
  exact rail_width hr (p:=p) ⟨(order_limits hp).1,(order_limits hp).2,fun _ => seam_bound hp⟩
    (by omega)

end JointSeam

end Feedback

#print axioms Feedback.rail_sq
#print axioms Feedback.rail_nn
#print axioms Feedback.rail_low
#print axioms Feedback.rail_pos
#print axioms Feedback.rail_one
#print axioms Feedback.rail_even
#print axioms Feedback.rail_ceiling
#print axioms Feedback.rail_premium
#print axioms Feedback.rail_join
#print axioms Feedback.rail_inc
#print axioms Feedback.rail_mono
#print axioms Feedback.rail_one_more
#print axioms Feedback.rail_two_more
#print axioms Feedback.rail_bonus
#print axioms Feedback.rail_pair_bonus
#print axioms Feedback.rail_choice
#print axioms Feedback.best_run
#print axioms Feedback.joint_pos
#print axioms Feedback.joint_le
#print axioms Feedback.joint_pair
#print axioms Feedback.joint_full
#print axioms Feedback.joint_thin
#print axioms Feedback.joint_mix
#print axioms Feedback.joint_split
#print axioms Feedback.step_square
#print axioms Feedback.even_prefix
#print axioms Feedback.even_rail
#print axioms Feedback.one_rail
#print axioms Feedback.odd_cap
#print axioms Feedback.odd_pair
#print axioms Feedback.odd_first
#print axioms Feedback.odd_extend
#print axioms Feedback.odd_prefix
#print axioms Feedback.odd_last
#print axioms Feedback.odd_rail
#print axioms Feedback.rail_width
#print axioms Feedback.sort_spots
#print axioms Feedback.pairs_ordered
#print axioms Feedback.order_limits
#print axioms Feedback.seam_partner
#print axioms Feedback.seam_inner
#print axioms Feedback.seam_bound
#print axioms Feedback.rail_pair_bound
