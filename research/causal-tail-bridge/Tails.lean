import Ranked

noncomputable section
namespace Tails
open Ranked Finset

-- A remaining cap is an auditor's threshold. The controller sees only
-- the current name and the receipt; it does not get this number back.
def top (t : ℚ) := raw t + 1/4

def tail (b c : ℚ) : ℚ := if b < c then 1 else 0

theorem tail_mono (b c d : ℚ) (h : c ≤ d) : tail b c ≤ tail b d := by
  unfold tail
  split_ifs <;> linarith

theorem prefix_tail (a b c : ℚ) : tail b (a+c) = tail (b-a) c := by
  unfold tail
  split_ifs <;> linarith

theorem tail_hard {U : Type} [Fintype U] (p c : U → ℚ) (b : ℚ)
    (np : ∀ i, 0 ≤ p i) (zero : (∑ i, p i * tail b (c i)) ≤ 0) :
    ∀ i, 0 < p i → c i ≤ b := by
  intro i pi'
  by_contra no
  have s : p i * tail b (c i) ≤ ∑ j, p j * tail b (c j) := by
    apply single_le_sum _ (mem_univ i)
    intro j _
    apply mul_nonneg (np j)
    unfold tail
    split_ifs <;> norm_num
  rw [tail,ite_eq_left (lt_of_not_ge no)] at s
  linarith

-- A hard-cap remapping can use a stochastic installation, but no draw
-- is allowed to violate any representative's hard cap.
theorem hard_remap {I N J U : Type} [Fintype U]
    (old peak : I → ℚ) (new bill : U → N → ℚ)
    (rep : J → I) (put : U → J → N) (near : I → J)
    (p : U → ℚ) (b : ℚ)
    (cost : ∀ u j, bill u (put u j) ≤ peak (rep j))
    (ok : ∀ j, (∑ u, p u * new u (put u j)) ≤ old (rep j))
    (hit : ∀ i, old (rep (near i)) ≤ old i+b ∧ peak (rep (near i)) ≤ peak i) :
    ∃ send : U → I → N, (∀ u i, bill u (send u i) ≤ peak i) ∧
      ∀ i, (∑ u, p u * new u (send u i)) ≤ old i+b := by
  refine ⟨fun u i => put u (near i),fun u i => ?_,fun i => ?_⟩
  · exact (cost u (near i)).trans (hit i).2
  exact (ok (near i)).trans (hit i).1

theorem missing_factor (W k h r : ℚ) (nh : 0 < h)
    (kw : k < W) (hk : h ≤ k)
    (left : k ≤ 2*h) (right : 2*h ≤ W) (ratio : r*(W-h)=W-k) :
    k*W*r ≤ 4*(W-k)*h := by
  have nr : 0 ≤ r := by
    by_contra bad
    have n := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge bad) (show 0 ≤ W-h by linarith)
    linarith
  have step := mul_le_mul left (show W ≤ 2*(W-h) by linarith)
    (show 0 ≤ W by linarith) (show 0 ≤ 2*h by linarith)
  have b := mul_le_mul_of_nonneg_right step nr
  nlinarith [congrArg (· * h) ratio]

-- Row inequalities extracted from the original positive-law experiment.
-- d is distance of the idle report to zero; if the common table has
-- no near-zero slot, d is at least one quarter.
structure Row (u m A C s f d b : ℚ) : Prop where
  skip : 0 ≤ s
  skip1 : s ≤ 1
  bad : 0 ≤ f
  idle : 0 ≤ d
  bought : 0 ≤ b
  gap : m ≤ s+f ∨ (m ≤ 1 ∧ 1/4 ≤ d)
  risk_bound : risk u+s/16+f/32+7*d/32 ≤ A
  price_eq : C = cost u-s/16+3*b/16

def loss (t A C : ℚ) := A + price t*C - (risk t+price t*cost t)
def up (t u : ℚ) := max (u-t) 0
def buyup (t u s : ℚ) := if t < u then 1-s else 0

theorem physical_price (t u m A C s f d b : ℚ) (lo : 0 ≤ t) (hi : t ≤ 1)
    (h : Row u m A C s f d b) :
    (u-t)^2/128 + m/32 ≤ loss t A C ∧ risk u+s/16 ≤ A := by
  obtain ⟨x,_,y,z,i,g,r,c⟩ := h
  obtain ⟨_,_,l,p,_⟩ := ranges t lo hi
  have left := mul_le_mul_of_nonneg_right p x
  have right := mul_nonneg (show 0 ≤ price t by linarith) i
  unfold loss
  rw [c]
  rcases g with h|⟨hh,j⟩ <;> constructor <;> nlinarith [price_identity t u]

theorem cap_event (t u s b q : ℚ) (nb : 0 ≤ b) (_s1 : s ≤ 1)
    (prob : q = (1-s+3*b)/4 * tail (top t) (top u) +
        (s+3*(1-b))/4 * tail (top t) (raw u))
    (lo : 0 ≤ t) (hi : u ≤ 1) :
    buyup t u s / 4 ≤ q := by
  rw [prob]
  unfold buyup tail top raw
  split_ifs <;> linarith

theorem hard_row (t u k A C s f d b : ℚ) (m : ℚ → ℚ)
    (pk : 1 ≤ k) (lo : 0 ≤ t) (hi : t ≤ 1) (nu : 0 ≤ u) (hu : u ≤ 1)
    (mm : m t ≤ 1) (nm : 0 ≤ m u) (grid : apart k t u)
    (h : Row u (m u) A C s f d b) (cap : buyup t u s ≤ 0) :
    m t ≤ 256*k*(A-risk t) := by
  obtain ⟨x,_,y,z,_,g,r,_⟩ := h
  have ok : risk u ≤ A := by linarith
  have n : 0 ≤ k := by linarith
  rcases grid with eq|left|right
  · subst u
    have e : m t ≤ 32*(A-risk t) := by rcases g with h|⟨j,w⟩ <;> linarith
    nlinarith [mul_le_mul_of_nonneg_right pk (sub_nonneg.mpr ok)]
  · have t1 : u ≤ t := by
      by_contra bad
      nlinarith [mul_nonpos_of_nonneg_of_nonpos n (show t-u ≤ 0 by linarith)]
    have t2 := left_separation t u t1 hi
    nlinarith [mul_le_mul_of_nonneg_left (show t-u ≤ 128*(A-risk t) by linarith) n]
  have t1 : t < u := by
    by_contra bad
    nlinarith [mul_nonpos_of_nonneg_of_nonpos n (show u-t ≤ 0 by linarith)]
  rw [buyup,ite_eq_left t1] at cap
  have bound : 1/256 ≤ A-risk t := by
    unfold risk at *
    nlinarith [mul_nonneg nu (sub_nonneg.mpr hu),mul_nonneg lo (sub_nonneg.mpr hi)]
  nlinarith [mul_le_mul_of_nonneg_left bound n]

theorem shift_trade (t u s A : ℚ)
    (lo : 0 ≤ t) (hi : t ≤ 1) (nu : 0 ≤ u) (hu : u ≤ 1)
    (ns : 0 ≤ s) (row : risk u+s/16 ≤ A) :
    |u-t| ≤ 128*(A-risk t)+4*buyup t u s*up t u := by
  unfold buyup up
  split_ifs with h
  · rw [abs_of_nonneg (sub_nonneg.mpr h.le),max_eq_left (sub_nonneg.mpr h.le)]
    have p := mul_nonneg ns (show 0 ≤ 1-(u-t) by linarith)
    have g := mul_nonneg (sub_nonneg.mpr h.le) (add_nonneg nu lo)
    unfold risk at *
    nlinarith
  rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt h))]
  linarith [left_separation t u (le_of_not_gt h) hi]

theorem miss_grid (k t u : ℚ) (m : ℚ → ℚ) (pk : 1 ≤ k)
    (nm : ∀ x, 0 ≤ m x) (mm : m t ≤ 1) (grid : apart k t u) :
    m t ≤ m u + 2*k*|u-t| := by
  have n : 0 ≤ 2*k := by linarith
  rcases grid with eq|left|right
  · subst u; simp
  · have q := mul_le_mul_of_nonneg_left (neg_le_abs (u-t)) n
    linarith [nm u]
  have q := mul_le_mul_of_nonneg_left (le_abs_self (u-t)) n
  linarith [nm u]

theorem coordinate_floor (t u k A C s f d b : ℚ) (m : ℚ → ℚ)
    (pk : 1 ≤ k) (lo : 0 ≤ t) (hi : t ≤ 1) (nu : 0 ≤ u) (hu : u ≤ 1)
    (mm : m t ≤ 1) (nm : ∀ x, 0 ≤ m x) (grid : apart k t u)
    (h : Row u (m u) A C s f d b) :
    (up t u)^2 ≤ 128*loss t A C ∧
    m t ≤ 32*loss t A C + 2*k*(128*(A-risk t)+4*(buyup t u s*up t u)) ∧
    m t ≤ 512*k^2*loss t A C := by
  obtain ⟨pay,row⟩ := physical_price _ _ _ _ _ _ _ _ _ lo hi h
  have z : m u ≤ 32*loss t A C := by nlinarith [sq_nonneg (u-t)]
  have trade := shift_trade t u s A lo hi nu hu h.skip row
  have gap := miss_grid k t u m pk nm mm grid
  refine ⟨?_,?_,?_⟩
  · unfold up
    rcases le_total (u-t) 0 with a|a
    · rw [max_eq_right a]; nlinarith [sq_nonneg (u-t),nm u]
    rw [max_eq_left a]; nlinarith [nm u]
  · nlinarith [mul_le_mul_of_nonneg_left trade (show 0 ≤ k by linarith)]
  have n : 0 ≤ 512*k^2 := by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left pay n)
  rcases grid with eq|left|right
  · subst u
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ k^2 by nlinarith) (nm t), nm t]
  · nlinarith [sq_nonneg (2*k*(t-u)-1),mul_nonneg (sq_nonneg k) (nm u)]
  nlinarith [sq_nonneg (2*k*(u-t)-1),mul_nonneg (sq_nonneg k) (nm u)]

section Moments
variable {I : Type} [Fintype I]

-- One request, without conditioning on which public seed is used.
theorem price_mean (p A C : I → ℚ) (t e : ℚ)
    (unit : ∑ i, p i = 1) (lo : 0 ≤ t) (hi : t ≤ 1)
    (r : (∑ i, p i*A i) ≤ risk t + e)
    (c : (∑ i, p i*C i) ≤ cost t) :
    (∑ i, p i*loss t (A i) (C i)) ≤ e := by
  have z : (∑ i, p i * (price t*C i)) = price t * ∑ i, p i*C i := by
    rw [mul_sum]; exact sum_congr rfl (fun i _ => by ring)
  unfold loss
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  rw [z,←sum_mul,←sum_mul,unit]
  obtain ⟨_,_,pp,_,_⟩ := ranges t lo hi
  linarith [mul_le_mul_of_nonneg_left c (show 0 ≤ price t by linarith)]

-- r is the upward active BUY fraction, d the upward address movement.
-- Weighted square argument, including the zero-tolerance endpoint.
theorem cross (p r d : I → ℚ) (δ e : ℚ)
    (np : ∀ i, 0 ≤ p i) (r0 : ∀ i, 0 ≤ r i) (r1 : ∀ i, r i ≤ 1)
    (d1 : ∀ i, d i ≤ 1) (d0 : ∀ i, 0 ≤ d i)
    (pos : 0 ≤ δ) (mr : (∑ i, p i*r i) ≤ 4*δ)
    (md : (∑ i, p i*(d i)^2) ≤ 128*e) :
    (∑ i, p i*(r i*d i))^2 ≤ 512*δ*e := by
  let M := ∑ i, p i*(r i*d i)
  change M^2 ≤ _
  by_cases a : δ = 0
  · have n : 0 ≤ M := sum_nonneg fun i _ =>
      mul_nonneg (np i) (mul_nonneg (r0 i) (d0 i))
    have b : M ≤ ∑ i, p i*r i :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (r0 i) (d1 i)) (np i)
    have z : M=0 := by linarith
    rw [z,a]; norm_num
  have v : ∀ i, 8*δ*M*(r i*d i) ≤ M^2*r i + 16*δ^2*(d i)^2 := by
    intro i
    have green := mul_nonneg (sq_nonneg M)
      (mul_nonneg (r0 i) (sub_nonneg.mpr (r1 i)))
    nlinarith [sq_nonneg (M*r i - 4*δ*d i)]
  have s := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (v i) (np i))
  simp only [mul_add,sum_add_distrib] at s
  have scal (x : ℚ) (y : I → ℚ) :
      (∑ i, p i*(x*y i)) = x*∑ i, p i*y i := by
    rw [mul_sum]; exact sum_congr rfl (fun i _ => by ring)
  rw [scal (8*δ*M) (fun i => r i*d i), scal (M^2) r, scal (16*δ^2) (fun i => d i^2)] at s
  have core : 4*δ * M^2 ≤ 4*δ * (512*δ*e) := by
    change 8*δ*M*M ≤ _ at s
    nlinarith [mul_le_mul_of_nonneg_left mr (sq_nonneg M),
      mul_le_mul_of_nonneg_left md (show 0 ≤ 16*δ^2 by positivity)]
  exact le_of_mul_le_mul_left core (show 0 < 4*δ by
    have h := lt_of_le_of_ne pos (Ne.symm a); linarith)

-- Flatten the joint table of publicly selected installations and
-- uniformly tested addresses, AFTER fixing the same address list.
theorem aggregate (p m excess gap r d : I → ℚ) (k x δ e : ℚ)
    (pk : 1 ≤ k) (nx : 0 ≤ x) (nd : 0 ≤ δ) (ne : 0 ≤ e)
    (np : ∀ i, 0 ≤ p i) (r0 : ∀ i, 0 ≤ r i) (r1 : ∀ i, r i ≤ 1)
    (d1 : ∀ i, d i ≤ 1) (d0 : ∀ i, 0 ≤ d i)
    (mm : k*x/4 ≤ ∑ i, p i*m i) (cap : (∑ i, p i*r i) ≤ 4*δ)
    (risk_limit : (∑ i, p i*excess i) ≤ e)
    (price_limit : (∑ i, p i*gap i) ≤ e)
    (energy : ∀ i, d i^2 ≤ 128*gap i)
    (order : ∀ i,
       m i ≤ 32*gap i+2*k*(128*excess i+4*(r i*d i)))
    (sat : ∀ i, m i ≤ 512*k^2*gap i) :
    x ≤ 2048*k*e ∧ x^2 ≤ (4096*x+524288*δ)*e := by
  have scal (a : ℚ) (b : I → ℚ) :
      (∑ i, p i*(a*b i)) = a*∑ i, p i*b i := by
    rw [mul_sum]; exact sum_congr rfl (fun i _ => by ring)
  have k0 : 0 < k := by linarith
  constructor
  · have z := sum_le_sum (s:=univ) fun i _ =>
      mul_le_mul_of_nonneg_left (sat i) (np i)
    rw [scal (512*k^2) gap] at z
    apply le_of_mul_le_mul_left _ k0
    nlinarith [mul_le_mul_of_nonneg_left price_limit
      (show 0 ≤ 512*k^2 by positivity)]
  have sq : (∑ i, p i*(d i)^2) ≤ 128*e := by
    have s := sum_le_sum (s:=univ) fun i _ =>
      mul_le_mul_of_nonneg_left (energy i) (np i)
    rw [scal 128 gap] at s
    linarith
  let y := ∑ i, p i*(r i*d i)
  have y2 : y^2 ≤ 512*δ*e := cross p r d δ e np r0 r1 d1 d0 nd cap sq
  have triangle : x ≤ 2048*e+32*y := by
    have q : ∀ i, m i ≤ 32*gap i + (256*k)*excess i + (8*k)*(r i*d i) := by
      intro i
      exact (order i).trans_eq (by ring)
    have z := sum_le_sum (s:=univ) fun i _ =>
      mul_le_mul_of_nonneg_left (q i) (np i)
    simp only [mul_add,sum_add_distrib] at z
    rw [scal 32 gap,scal (256*k) excess,scal (8*k) (fun i => r i*d i)] at z
    apply le_of_mul_le_mul_left _ k0
    unfold y
    nlinarith [mul_le_mul_of_nonneg_left risk_limit k0.le,
      mul_le_mul_of_nonneg_right pk ne]
  nlinarith [mul_le_mul_of_nonneg_right triangle nx, sq_nonneg (x-32*y)]

end Moments

theorem transition (x k δ e : ℚ) (_pk : 1 ≤ k) (px : 0 < x)
    (_nd : 0 ≤ δ) (ne : 0 ≤ e)
    (plateau : x ≤ 2048*k*e) (bend : x^2 ≤ (4096*x+524288*δ)*e) :
    x ≤ 524288*(1+min (δ/x) k)*e := by
  rcases le_total (δ/x) k with h|h
  · rw [min_eq_left h]
    apply le_of_mul_le_mul_left _ px
    have eq : x*(524288*(1+δ/x)*e) = 524288*(x+δ)*e := by
      have t' : x*(δ/x)=δ := mul_div_cancel₀ δ px.ne'
      calc
        _ = 524288*(x+x*(δ/x))*e := by ring
        _ = _ := by rw [t']
    rw [eq]
    nlinarith [mul_nonneg px.le ne]
  rw [min_eq_right h]
  nlinarith [mul_le_mul_of_nonneg_right _pk ne]

-- The capped upper uses only actual addresses, no new sensor rows.
-- The law of one ideal row is a fixed mixture of two ordered charges.
def paidTail (t c : ℚ) : ℚ := (3*tail c (raw t)+tail c (top t))/4

theorem row_dominance (t v b A C : ℚ) (nt : 0 ≤ t) (_nv : 0 ≤ v) (hv : v ≤ 1)
    (nb : 0 ≤ b) (_hb : b ≤ 1)
    (score : 3/16+(1/2-v*strength t)/4 ≤ A)
    (bill : C=raw t+(v+3*b)/16) :
    (1-v)*(5/16)+v*risk t ≤ A ∧
    (1-v)*raw 0+v*cost t ≤ C ∧
    (∀ c : ℚ, (1-v)*tail c (raw 0)+v*paidTail t c ≤
      (1-(v+3*b)/4)*tail c (raw t)+(v+3*b)/4*tail c (top t)) := by
  obtain ⟨h,h'⟩ := ideal t
  refine ⟨?_,?_,?_⟩
  · nlinarith [congrArg (v*·) h]
  · have rr : raw 0 ≤ raw t := by unfold raw; linarith
    nlinarith [mul_le_mul_of_nonneg_left rr (sub_nonneg.mpr hv),congrArg (v*·) h']
  intro c
  have rc := tail_mono c (raw 0) (raw t) (by unfold raw; linarith)
  have tc := tail_mono c (raw t) (top t) (by unfold top; linarith)
  unfold paidTail
  nlinarith [mul_le_mul_of_nonneg_left rc (sub_nonneg.mpr hv),
    mul_le_mul_of_nonneg_left tc nb]

theorem down_tail (lo t : ℚ) (h : lo ≤ t) :
    cost lo ≤ cost t ∧ ∀ c, paidTail lo c ≤ paidTail t c := by
  constructor
  · unfold cost; linarith
  intro c
  have v := tail_mono c (raw lo) (raw t) (by unfold raw;linarith)
  have w := tail_mono c (top lo) (top t) (by unfold top raw;linarith)
  unfold paidTail
  linarith

theorem chord (t l r : ℚ) :
    r*risk (t-l)+l*risk (t+r)=(l+r)*(risk t+l*r/128) ∧
    r*cost (t-l)+l*cost (t+r)=(l+r)*cost t := by
  unfold risk cost
  constructor <;> ring

theorem rare_up (t l r c : ℚ) (nl : 0 ≤ l) (nr : 0 ≤ r) :
    r*paidTail (t-l) c+l*paidTail (t+r) c ≤ (l+r)*paidTail t c+l := by
  have down := (down_tail (t-l) t (by linarith)).2 c
  have unit (u : ℚ) : 0 ≤ paidTail u c ∧ paidTail u c ≤ 1 := by
    unfold paidTail tail
    split_ifs <;> norm_num
  nlinarith [mul_le_mul_of_nonneg_left down nr,
    mul_le_mul_of_nonneg_left (unit (t+r)).2 nl,
    mul_nonneg nl (unit t).1]

theorem single_drop (t l : ℚ) (nt : 0 ≤ t) (nl : 0 ≤ l) (hl : l ≤ t) :
    risk (t-l) ≤ risk t + 3*l/128 := by
  unfold risk
  nlinarith [mul_nonneg nl nt, mul_nonneg nl (sub_nonneg.mpr hl)]

-- The top M addresses and multiples of 8 form the always-kept set.
theorem anchor_count (k n z M h : ℚ) (large : 64 ≤ z) (limit : z ≤ k)
    (size : n ≤ 2*k) (ceiling : M*z ≤ 14*k+z) (pad : h ≤ n/8+1+M) :
    2*h ≤ k := by
  have z0 : 0 < z := by linarith
  apply le_of_mul_le_mul_left _ z0
  nlinarith [mul_le_mul_of_nonneg_left pad z0.le,
    mul_le_mul_of_nonneg_left size z0.le,
    mul_nonneg (show 0 ≤ z-64 by linarith) (show 0 ≤ k by linarith)]

theorem anchor_shift (k z M l r : ℚ)
    (large : 64 ≤ z) (limit : z ≤ k) (ceil0 : 14*k ≤ M*z)
    (ceil1 : M*z ≤ 14*k+z) (left : l ≤ 7) (nl : 0 ≤ l)
    (right : M ≤ r) (hr : r ≤ M+7) :
    2*k*l ≤ z*(l+r) ∧ z*l*r ≤ 154*k := by
  have z0 : 0 ≤ z := by linarith
  have k0 : 0 ≤ k := by linarith
  have aux : z*r ≤ 22*k := by nlinarith [mul_le_mul_of_nonneg_left hr z0]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left left k0, mul_nonneg z0 nl,
      mul_le_mul_of_nonneg_left right z0]
  nlinarith [mul_le_mul_of_nonneg_left aux nl, mul_le_mul_of_nonneg_left left k0]

theorem upper_constants (x z e : ℚ) (nx : 0 ≤ x) (_nz : 0 ≤ z) (ne : 0 ≤ e)
    (upper : (z < 64 ∧ 64*e ≤ 21*x) ∨ (64 ≤ z ∧ 32*z*e ≤ 77*x)) :
    (1+z)*e ≤ 22*x := by
  rcases upper with ⟨h,g⟩|⟨h,g⟩
  · nlinarith [mul_le_mul_of_nonneg_right h.le ne]
  nlinarith [mul_le_mul_of_nonneg_right h ne]

-- W=2, risk and mean fees expressed in units of 1/64.
-- p,q are *probabilities* of exceeding the levels 12 and 28.
theorem tiny_support (r h p q : ℚ)
    (rr : 15 ≤ r) (hh : 15 ≤ h) (np : 0 ≤ p) (nq : 0 ≤ q)
    (improve : r < 20 → 1/4 ≤ p)
    (force : (r < 16 ∨ (h < 16 ∧ r < 20)) → (1 ≤ p ∧ 1/4 ≤ q)) :
    80 ≤ r + 4*h + 20*q ∧ 245 ≤ 4*r + 11*h + 20*p := by
  by_cases s : r < 16 ∨ (h < 16 ∧ r < 20)
  · obtain ⟨a,b⟩ := force s
    constructor <;> linarith
  by_cases t : r < 20
  · have a : 16 ≤ r := le_of_not_gt (fun g => s (Or.inl g))
    have b : 16 ≤ h := le_of_not_gt (fun g => s (Or.inr ⟨g,t⟩))
    constructor <;> linarith [improve t]
  constructor <;> linarith

theorem tiny_lower (r h c p q e δ : ℚ)
    (r_ok : r ≤ 16+e) (h_ok : h ≤ 15+e) (cap : q ≤ δ)
    (a : 80 ≤ r+4*h+20*q) (b : 245 ≤ 4*r+11*h+20*p)
    (d : 272 ≤ 4*r+c+12*h) :
    4/5-4*δ ≤ e ∧ (p ≤ 1/4+δ → 11/15-4*δ/3 ≤ e) ∧
    (c ≤ 16 → 3/4 ≤ e) := by
  exact ⟨by linarith,fun _ => by linarith,fun _ => by linarith⟩

theorem tiny_mix (y : ℚ) (_ny : 0 ≤ y) (hy : y ≤ 4/5) :
    let x := 4/5-y
    let z : ℚ := 1/5
    0 ≤ x ∧ x+y+z=1 ∧
    16*x+15*y+20*z=16+x ∧ 16*x+15*y+15*z=15+x ∧
    16*x+32*y+12*z=16+16*y-4*z ∧ 16*x+32*y+32*z ≤ 32 ∧
    x/4+y=1/4+(3*y-z)/4 ∧ y/4 ≤ 1/4 := by
  dsimp
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem tiny_caps (δ : ℚ) (nd : 0 ≤ δ) :
    let u := min (4/5) (4*δ)
    let v := min u ((4*δ+1/5)/3)
    let w := min u (1/20)
    (0 ≤ w ∧ w ≤ v ∧ v ≤ u ∧ u ≤ 4/5) ∧
    u/4 ≤ δ ∧ (3*v-1/5)/4 ≤ δ ∧ (3*w-1/5)/4 ≤ δ ∧
    16*w - 4/5 ≤ 0 ∧
    4/5-u=max 0 (4/5-4*δ) ∧
    4/5-v=max (max 0 (4/5-4*δ)) (11/15-4*δ/3) ∧
    4/5-w=max (3/4) (4/5-4*δ) := by
  dsimp
  have mx (p t s : ℚ) : p - min t s = max (p-t) (p-s) := by
    rcases le_total t s with h|h
    · rw [min_eq_left h, max_eq_left (by linarith : p-s ≤ p-t)]
    rw [min_eq_right h, max_eq_right (by linarith : p-t ≤ p-s)]
  have m := min_le_left (4/5:ℚ) (4*δ)
  have n := min_le_right (4/5:ℚ) (4*δ)
  have q : (0:ℚ) ≤ min (4/5) (4*δ) := le_min (by norm_num) (by linarith)
  have i := min_le_left (min (4/5:ℚ) (4*δ)) (1/20)
  have j := min_le_right (min (4/5:ℚ) (4*δ)) (1/20)
  have s := min_le_right (min (4/5:ℚ) (4*δ)) ((4*δ+1/5)/3)
  have eq : (4/5:ℚ)-min (4/5) (4*δ)=max 0 (4/5-4*δ) := by rw [mx,sub_self]
  refine ⟨⟨le_min q (by norm_num),le_min i (by linarith),min_le_left _ _,m⟩,
     by linarith,by linarith,by linarith,by linarith,eq,?_,?_⟩
  · rw [mx,eq]; congr 1; ring
  rw [mx,eq,show (4/5:ℚ)-1/20=3/4 by norm_num,max_comm,←max_assoc,
    max_eq_left (by norm_num : (0:ℚ) ≤ 3/4)]

theorem swapped :
    ((1/2:ℚ)*16+(1/2)*20) = 18 ∧
    ((1/2:ℚ)*20+(9/20)*15+(1/20)*25) = 18 ∧
    ((1/2:ℚ)*16+(1/2)*28) = 22 ∧
    ((1/2:ℚ)*12+(1/2)*32) = 22 ∧
    ((1/2:ℚ)*(1/4)) = 1/8 ∧
    ((1/2:ℚ)*(3/4)) = 3/8 ∧
    ((1/2:ℚ)*(1/4)+(1/2)) = 5/8 := by norm_num

end Tails
end

#print axioms Tails.tail_mono
#print axioms Tails.prefix_tail
#print axioms Tails.tail_hard
#print axioms Tails.hard_remap
#print axioms Tails.missing_factor
#print axioms Tails.physical_price
#print axioms Tails.cap_event
#print axioms Tails.hard_row
#print axioms Tails.shift_trade
#print axioms Tails.miss_grid
#print axioms Tails.coordinate_floor
#print axioms Tails.price_mean
#print axioms Tails.cross
#print axioms Tails.aggregate
#print axioms Tails.transition
#print axioms Tails.row_dominance
#print axioms Tails.down_tail
#print axioms Tails.chord
#print axioms Tails.rare_up
#print axioms Tails.single_drop
#print axioms Tails.anchor_count
#print axioms Tails.anchor_shift
#print axioms Tails.upper_constants
#print axioms Tails.tiny_support
#print axioms Tails.tiny_lower
#print axioms Tails.tiny_mix
#print axioms Tails.tiny_caps
#print axioms Tails.swapped
