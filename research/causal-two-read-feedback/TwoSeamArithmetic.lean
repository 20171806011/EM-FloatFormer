import TwoAlignedCuts

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section RateChecks

variable {n m d p j z : ℕ} {x y : ℝ}

def rootTest (d p : ℕ) := (1092*d)^2+(455*d+265*p)^2

def rateDisc (j : ℤ) := (58866*j)^2-4*(30758*j-10112400)*(61516+j)*j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem divisibility_check : ∀ i : Fin 164,
    (10112400-(i.val+1)*(2650+(i.val+1)))%(30758*(i.val+1))≠0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem disc_check : ∀ i : Fin 198,
    (rateDisc (i.val+329)).natAbs.sqrt^2≠(rateDisc (i.val+329)).natAbs := by
  decide +kernel

theorem rate_not_square (hl : 329≤j) (hu : j≤526) (z : ℤ) :
    rateDisc j≠z^2 := by
  intro he
  let i : Fin 198 := ⟨j-329,by omega⟩
  have h := disc_check i
  have hi : (i.val:ℤ)+329=j := by unfold i;dsimp;omega
  rw [hi,he,Int.natAbs_pow,pow_two z.natAbs,Nat.sqrt_eq,pow_two] at h
  exact h rfl

theorem rate_equation (hp : 0<p) (hz : rootTest d p=z^2) :
    ∃ j : ℕ,0<j ∧ j*(30758*d+2650*p+j)=10112400*p^2 := by
  unfold rootTest at hz
  have he : (13*z)^2=(15379*d+1325*p)^2+10112400*p^2 := by linarith only [hz]
  have hh : 15379*d+1325*p<13*z := by
    apply lt_of_pow_lt_pow_left₀ 2 (by omega)
    rw [he]
    exact Nat.lt_add_of_pos_right (by positivity)
  refine ⟨13*z-(15379*d+1325*p),by omega,?_⟩
  generalize hj : 13*z-(15379*d+1325*p)=j
  have ht : 13*z=j+(15379*d+1325*p) := by omega
  rw [ht] at he
  linarith only [he]

theorem no_even_rate (hn : 2≤n) (z : ℕ) : rootTest n 1≠z^2 := by
  intro he
  obtain ⟨j,hj,hh⟩ := rate_equation (by decide : 0<1) he
  have hu : j≤164 := by
    have ht := mul_le_mul_of_nonneg_left hn (Nat.zero_le j)
    linarith only [ht,hh,Nat.zero_le (j^2)]
  let i : Fin 164 := ⟨j-1,by omega⟩
  have hh' := divisibility_check i
  rw [show i.val+1=j by unfold i;dsimp;omega] at hh'
  apply hh'
  apply Nat.dvd_iff_mod_eq_zero.mp
  refine ⟨n,?_⟩
  have ht : 10112400=j*(2650+j)+30758*j*n := by linarith only [hh]
  rw [ht,Nat.add_sub_cancel_left]

end RateChecks

section RateRoots

variable {n m d p j z : ℕ} {x y : ℝ}

theorem odd_toll (hp : 4≤p) (hd : d+2*p=p^2+2)
    (he : j*(30758*d+2650*p+j)=10112400*p^2) :
    329≤j ∧ j≤526 := by
  have hh : 0<p^2 := pow_pos (by omega) _
  have ha : 5*p^2≤8*d := by
    linarith only [hd,Nat.mul_le_mul hp hp,show 4*p≤p^2 by nlinarith,show 16*p≤3*p^2+16 by nlinarith]
  have hu : j≤526 := by
    by_contra! hz
    have ht := mul_le_mul_of_nonneg_right (show 527≤j by omega) (Nat.zero_le (30758*d+2650*p+j))
    linarith only [ht,he,ha,hh,Nat.zero_le p,Nat.zero_le j]
  have ht : 30758*d+2650*p+j≤30758*p^2 := by linarith only [hp,hd,hu]
  have hl : 329≤j := by
    by_contra! hz
    have hv := Nat.mul_le_mul (show j≤328 by omega) ht
    linarith only [hv,he,hh]
  exact ⟨hl,hu⟩

theorem no_odd_rate (hp : 4≤p) (hd : d+2*p=p^2+2) (z : ℕ) :
    rootTest d p≠z^2 := by
  intro he
  obtain ⟨j,_,hh⟩ := rate_equation (by omega : 0<p) he
  obtain ⟨hl,hu⟩ := odd_toll hp hd hh
  have h : ((30758*(j:ℤ)-10112400)*p^2-58866*(j:ℤ)*p+(61516+(j:ℤ))*j)=0 := by
    have hd' : (d:ℤ)+2*p=(p:ℤ)^2+2 := by exact_mod_cast hd
    have hh' : (j:ℤ)*(30758*d+2650*p+j)=10112400*(p:ℤ)^2 := by exact_mod_cast hh
    linarith only [hh',congrArg (fun t : ℤ => t*j) hd']
  apply rate_not_square hl hu (2*(30758*(j:ℤ)-10112400)*p-58866*j)
  unfold rateDisc
  linarith only [congrArg (fun t : ℤ => t*(30758*j-10112400)) h]

theorem rat_square_nat (u : ℚ) (h : (u:ℝ)^2=(n:ℝ)) :
    n=u.num.natAbs^2 := by
  have hh : u^2=(n:ℚ) := Rat.cast_injective (α:=ℝ) (by push_cast;exact h)
  have he := congrArg (fun v : ℚ => v.num.natAbs) hh
  change (u^2).num.natAbs=(n:ℚ).num.natAbs at he
  rw [Rat.num_pow,Rat.num_natCast,Int.natAbs_natCast,Int.natAbs_pow] at he
  exact he.symm

end RateRoots

section RatePolynomial

variable {n m d p j z : ℕ} {x y : ℝ}

def leadingNum (n : ℕ) := if n%2=0 then 1 else n+1
def leadingDen (n : ℕ) := if n%2=0 then n else n^2+1

theorem first_fraction (hn : 2≤n) :
    seam n 0=(leadingNum n:ℝ)/leadingDen n := by
  have h : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  rw [seam_grid (by omega)]
  rcases show n%2=0 ∨ n%2=1 by omega with he|he
  · simp [markIndex,denomNat,leadingNum,leadingDen,he]
    field_simp
  simp [markIndex,denomNat,leadingNum,leadingDen,he]

theorem first_nonsquare (hn : 2≤n) (z : ℕ) :
    rootTest (leadingDen n) (leadingNum n)≠z^2 := by
  unfold leadingDen leadingNum
  split
  · exact no_even_rate hn z
  · exact no_odd_rate (by omega) (by ring) z

def ratePolynomial (d p m j : ℕ) : ℤ :=
  (455*(d:ℤ)+265*p)*(100*(m:ℤ)^2-(2*(m:ℤ)+j)^2)-21840*d*m*(2*(m:ℤ)+j)

theorem rate_solve (hm : 0<m) (h : ratePolynomial d p m j=0) :
    ∃ z : ℕ,rootTest d p=z^2 := by
  let D := 455*d+265*p
  let U := 2*m+j
  have he : (D:ℝ)*(100*(m:ℝ)^2-(U:ℝ)^2)=21840*(d:ℝ)*m*U := by
    unfold D U
    exact_mod_cast (sub_eq_zero.mp h)
  let q : ℚ := (D*U+10920*(d:ℚ)*m)/(10*m)
  refine ⟨_,rat_square_nat q ?_⟩
  unfold q rootTest
  push_cast
  rw [div_pow,div_eq_iff (by positivity)]
  have ht : (D:ℝ)=455*d+265*(p:ℝ) := by unfold D;push_cast;rfl
  rw [←ht]
  linarith only [congrArg (fun t : ℝ => t*D) he]

theorem rate_unsolved (hn : 2≤n) (hm : 0<m) (j : ℕ) :
    ratePolynomial (leadingDen n) (leadingNum n) m j≠0 := by
  intro he
  obtain ⟨z,hz⟩ := rate_solve hm he
  exact first_nonsquare hn z hz

end RatePolynomial

section RateGap

variable {n m d p j z : ℕ} {x y : ℝ}

theorem first_den_pos (hn : 2≤n) : 0<leadingDen n := by
  unfold leadingDen
  split <;> omega

theorem first_den_le (n : ℕ) : leadingDen n≤n^2+1 := by
  unfold leadingDen
  split <;> nlinarith only [Nat.zero_le n]

theorem rate_line (hx : unitPt x) :
    (455+265*unitLine signalRate x)*(100-(2+x)^2)=21840*(2+x) := by
  have hh := speed_nonzero hx
  rw [unitLine,normValue,span_rate,show signalRate 0=5/9 by norm_num [signalRate,speedQ],
    signalRate,show 100-(2+x)^2=100*(1-speedQ x^2) by unfold speedQ;ring]
  have ht : 2+x=10*speedQ x := by unfold speedQ;ring
  rw [ht]
  field_simp
  ring

theorem rate_integer (hn : 2≤n) (hx : unitPt x) (he : (m:ℝ)*x=j) :
    (ratePolynomial (leadingDen n) (leadingNum n) m j:ℝ)=
      265*leadingDen n*(100-(2+x)^2)*m^2*(seam n 0-unitLine signalRate x) := by
  have hp := first_den_pos hn
  unfold ratePolynomial
  push_cast
  rw [←he,first_fraction hn]
  have h := congrArg (fun t : ℝ => t*leadingDen n*(m:ℝ)^2) (rate_line hx)
  have ht : (leadingDen n:ℝ)*((leadingNum n:ℝ)/leadingDen n)=leadingNum n :=
    mul_div_cancel₀ _ (by positivity)
  linarith only [h,congrArg (fun t : ℝ => t*(100-(2+x)^2)*(m:ℝ)^2) ht]

theorem first_separated (hn : 2≤n) (hm : 0<m)
    (hx : unitPt x) (he : (m:ℝ)*x=j) :
    1≤26500*(n^2+1:ℝ)*m^2*|unitLine signalRate x-seam n 0| := by
  have hh : (1:ℝ)≤ |(ratePolynomial (leadingDen n) (leadingNum n) m j:ℝ)| := by
    exact_mod_cast Int.one_le_abs (rate_unsolved hn hm j)
  have hu : 0≤100-(2+x)^2 := by nlinarith only [hx.1,hx.2]
  rw [rate_integer hn hx he,abs_mul,abs_of_nonneg (by positivity :
    (0:ℝ)≤265*leadingDen n*(100-(2+x)^2)*m^2),abs_sub_comm] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hd : (leadingDen n:ℝ)≤n^2+1 := by exact_mod_cast first_den_le n
  linarith only [hd,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (leadingDen n)) (sq_nonneg (2+x))]

end RateGap

section RateSeparation

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}
variable {R V x y : ℝ}

variable {a c q : ℝ} {v : Plane J} {t : Facing J} {s : Socket J} {B : BallTables J (Cell G) K L}
variable {hg : CutsIn G} {hs : StrictMonoOn f (Set.Icc 0 1)} {k : ℕ}
variable {n : ℕ}
variable {δ l u : ℝ} {i : ℕ}

theorem finite_position (hg : CutsIn G) (hd : routeDomain true G m)
    (hx : Listed G x) :
    ∃ d : ℕ,0<d ∧ d≤2^m ∧ ∃ j : ℕ,(d:ℝ)*x=j := by
  rcases hx with rfl|rfl|hx
  · exact ⟨1,by decide,one_le_pow₀ (by norm_num),0,by norm_num⟩
  · exact ⟨1,by decide,one_le_pow₀ (by norm_num),1,by norm_num⟩
  obtain ⟨k,hk,hi⟩ := Finset.mem_biUnion.mp (wall_grid hg hd hx)
  obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp h).2
  have hu : 0<2^k-2^i := Nat.lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_range.mp hj)
  exact ⟨_,hu,(Nat.sub_le _ _).trans (pow_le_pow_right₀ (by norm_num)
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk))),j,mul_div_cancel₀ _ (by positivity)⟩

theorem missed_price (hn : 2≤n) (hg : CutsIn G) (hd : routeDomain true G m)
    (ht : marksHit (unitLine signalRate) n G δ) :
    1≤26500*(n^2+1:ℝ)*(2:ℝ)^(2*m)*δ := by
  obtain ⟨x,hx,he⟩ := ht _ (marked.mpr ⟨0,by omega,rfl⟩)
  have ha := listed_unit hg hx
  obtain ⟨d,hp,hu,j,hj⟩ := finite_position hg hd hx
  apply (first_separated hn hp ha hj).trans
  rw [mul_comm 2 m,pow_mul]
  have hh : (d:ℝ)≤(2:ℝ)^m := by exact_mod_cast hu
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2)
    (by positivity)) he (abs_nonneg _) (by positivity)

theorem rate_no_floor [Fintype M] [Fintype K] [Fintype L] [Nonempty M]
    (t : Facing J) (hb : Function.Surjective b) (hn : 2≤n) (hk : Fintype.card K=n+1) :
    ¬fogFits true (rateFog t ∘ axisAt b) M K L (9*((265/819)/railCap n)^2) := by
  rw [←span_rate,balanced_labels (rate_linear t) (rate_facing t) hb
    (radius_separates _ (by norm_num [signalRate,speedQ])) (by omega) hk]
  rintro ⟨h,_⟩
  obtain ⟨G,_,hg,hd,ht⟩ := (shadow_exact (rate_linear t)).mpr h
  have hh := missed_price hn hg hd ht
  rw [mul_zero] at hh
  norm_num at hh

end RateSeparation

end Feedback

#print axioms Feedback.divisibility_check
#print axioms Feedback.disc_check
#print axioms Feedback.rate_not_square
#print axioms Feedback.rate_equation
#print axioms Feedback.no_even_rate
#print axioms Feedback.odd_toll
#print axioms Feedback.no_odd_rate
#print axioms Feedback.rat_square_nat
#print axioms Feedback.first_fraction
#print axioms Feedback.first_nonsquare
#print axioms Feedback.rate_solve
#print axioms Feedback.rate_unsolved
#print axioms Feedback.first_den_pos
#print axioms Feedback.first_den_le
#print axioms Feedback.rate_line
#print axioms Feedback.rate_integer
#print axioms Feedback.first_separated
#print axioms Feedback.finite_position
#print axioms Feedback.missed_price
#print axioms Feedback.rate_no_floor
