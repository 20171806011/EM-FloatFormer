import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace ActiveCoins

/- Centred roots (2i+7+σy)/14. Moments of a single event. -/
def poly (m l h b j s y : ℝ) :=
  (391+392*s+3*y^2)*m+(42+56*s)*(2*l+y*h)+12*b+12*y*j

theorem root_expand (i s y v : ℝ) (hv : v^2=1) :
    let t := (2*i+7+v*y)/14
    196*(1+3*t^2+4*s*t) = poly 1 i v (i^2-4) (v*i) s y := by
  dsimp [poly]
  linarith only [congrArg (fun z => 3*y^2*z) hv]

theorem moments (m l h b j : ℝ) :
    (∀ (s y : ℝ), (s=1/4 ∨ s= -1/4) → 0<y → y<1 → poly m l h b j s y=0) ↔
      m=0 ∧ l=0 ∧ h=0 ∧ b=0 ∧ j=0 := by
  constructor
  · intro eq
    have e := eq (1/4) (1/4) (Or.inl rfl) (by norm_num) (by norm_num)
    have f := eq (1/4) (1/2) (Or.inl rfl) (by norm_num) (by norm_num)
    have g := eq (1/4) (3/4) (Or.inl rfl) (by norm_num) (by norm_num)
    have k := eq (-1/4) (1/4) (Or.inr rfl) (by norm_num) (by norm_num)
    have r := eq (-1/4) (1/2) (Or.inr rfl) (by norm_num) (by norm_num)
    unfold poly at *
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
    simp [poly]

structure Seven where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  g : ℕ

def cap (q : ℕ) (x : Seven) :=
  x.a≤q ∧ x.b≤q ∧ x.c≤q ∧ x.d≤q ∧ x.e≤q ∧ x.f≤q ∧ x.g≤q
def count (x : Seven) := x.a+x.b+x.c+x.d+x.e+x.f+x.g
def center (x : Seven) := 3*x.a+2*x.b+x.c=x.e+2*x.f+3*x.g
def sq (x : Seven) := 9*x.a+4*x.b+x.c+x.e+4*x.f+9*x.g
def good (q i : ℕ) (x y : Seven) :=
  cap q x ∧ cap q y ∧ count x=i ∧ count y=i ∧ center x ∧ center y ∧ sq x+sq y=8*i
def possible (q i : ℕ) := ∃ x y, good q i x y
def allowed (n i : ℕ) := i ≤ n ∧ i ≠ 1 ∧ i+1 ≠ n
def plus (x y : Seven) :=
  Seven.mk (x.a+y.a) (x.b+y.b) (x.c+y.c) (x.d+y.d) (x.e+y.e) (x.f+y.f) (x.g+y.g)
def compl7 (q : ℕ) (x : Seven) :=
  Seven.mk (q-x.a) (q-x.b) (q-x.c) (q-x.d) (q-x.e) (q-x.f) (q-x.g)

section Counts
variable {q i r j n : ℕ}
theorem seven_bound {x : Seven} (h : cap q x) : count x ≤ 7*q := by
  unfold cap at h; unfold count; omega

theorem one_center {x : Seven} (h : center x) (k : count x=1) : sq x=0 := by
  unfold center at h; unfold count at k; unfold sq
  have : x.a+x.b+x.c=0 := by
    by_contra hn
    have : x.e+x.f+x.g=0 := by omega
    omega
  omega

theorem not_one : ¬ possible q 1 := by
  rintro ⟨x,y,_,_,hx,hy,a,b,s⟩
  have := one_center a hx
  have := one_center b hy
  omega

theorem reverse_seven {x : Seven} (hc : cap q x) (he : center x) :
    cap q (compl7 q x) ∧ count (compl7 q x) = 7*q - count x ∧
    center (compl7 q x) ∧ sq (compl7 q x) + sq x=28*q := by
  rcases hc with ⟨a,b,c,d,e,f,g⟩
  have ea := Nat.sub_add_cancel a
  have eb := Nat.sub_add_cancel b
  have ec := Nat.sub_add_cancel c
  have ed := Nat.sub_add_cancel d
  have ee := Nat.sub_add_cancel e
  have ef := Nat.sub_add_cancel f
  have eg := Nat.sub_add_cancel g
  simp only [cap,count,center,sq,compl7] at *
  refine ⟨⟨Nat.sub_le _ _,Nat.sub_le _ _,Nat.sub_le _ _,Nat.sub_le _ _,Nat.sub_le _ _,
    Nat.sub_le _ _,Nat.sub_le _ _⟩,?_,?_,?_⟩
  · apply Nat.eq_sub_of_add_eq; linarith
  · linarith
  · linarith

theorem complement_count (h : possible q i) : possible q (7*q-i) := by
  rcases h with ⟨x,y,hx,hy,a,b,c,d,e⟩
  obtain ⟨u,f,p,s⟩ := reverse_seven hx c
  obtain ⟨v,g,t,w⟩ := reverse_seven hy d
  rw [a] at f
  rw [b] at g
  exact ⟨compl7 q x,compl7 q y,u,v,f,g,p,t,by omega⟩


theorem mask_necessary (h : possible q i) : allowed (7*q) i := by
  have k := complement_count h
  have a : i ≤ 7*q := by
    obtain ⟨x,_,hx,_,e,_⟩ := h
    rw [←e]; exact seven_bound hx
  have b : i≠1 := by rintro rfl; exact not_one h
  have c : 7*q-i≠1 := by intro e;rw [e] at k; exact not_one k
  unfold allowed; omega

theorem concatenate (u : possible q i) (v : possible r j) : possible (q+r) (i+j) := by
  rcases u with ⟨x,y,h⟩
  rcases v with ⟨z,t,k⟩
  refine ⟨plus x z,plus y t,?_⟩
  simp only [good,cap,count,center,sq,plus] at *
  omega

theorem half_base (hi : i≤7) (hne : i≠1) : possible 2 i := by
  have u : i=0 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases u with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,by norm_num [good,cap,count,center,sq]⟩
  · exact ⟨⟨0,1,0,0,0,1,0⟩,⟨0,1,0,0,0,1,0⟩,by norm_num [good,cap,count,center,sq]⟩
  · exact ⟨⟨0,0,2,0,0,1,0⟩,⟨1,0,0,1,0,0,1⟩,by norm_num [good,cap,count,center,sq]⟩
  · exact ⟨⟨0,2,0,0,0,2,0⟩,⟨0,2,0,0,0,2,0⟩,by norm_num [good,cap,count,center,sq]⟩
  · exact ⟨⟨1,0,1,1,1,0,1⟩,⟨1,0,1,1,1,0,1⟩,by norm_num [good,cap,count,center,sq]⟩
  · exact ⟨⟨1,0,2,1,0,1,1⟩,⟨1,0,2,1,0,1,1⟩,by norm_num [good,cap,count,center,sq]⟩
  · exact ⟨⟨1,1,1,1,1,1,1⟩,⟨1,1,1,1,1,1,1⟩,by norm_num [good,cap,count,center,sq]⟩

theorem base (hi : allowed 14 i) : possible 2 i := by
  unfold allowed at hi
  by_cases le : i≤7
  · exact half_base le hi.2.1
  have hc := complement_count (half_base (i:=14-i) (by omega) (by omega))
  rw [show 7*2-(14-i)=i by omega] at hc
  exact hc

theorem split (hn : 14≤n) (ht : allowed (n+n) i) :
    ∃ a b, allowed n a ∧ allowed n b ∧ a+b=i := by
  unfold allowed at *
  by_cases k : i+2≤n
  · exact ⟨0,i,by omega⟩
  by_cases p : i=n-1
  · exact ⟨2,n-3,by omega⟩
  by_cases l : i=n
  · exact ⟨0,n,by omega⟩
  by_cases t : i=n+1
  · exact ⟨3,n-2,by omega⟩
  exact ⟨n,i-n,by omega⟩

theorem size (k : ℕ) : 2≤2^(k+1) := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

theorem spectrum (k i : ℕ) : possible (2^(k+1)) i ↔ allowed (7*2^(k+1)) i := by
  refine ⟨mask_necessary,?_⟩
  induction k generalizing i with
  | zero => exact base
  | succ k ih =>
    rw [pow_succ, Nat.mul_two, Nat.mul_add]
    intro hi
    obtain ⟨a,b,ha,hb,e⟩ := split (by have := size k; omega) hi
    rw [←e]
    exact concatenate (ih a ha) (ih b hb)

theorem middle_prices (hp : allowed n i) (hm : allowed n j)
    (lo : n<i+j) (hi : i+j<n+n) :
    1 ≤ i+j-n ∧ i+j-n+2 ≤ n ∧ ((i=0 ∨ i=n) ∨ j=0 ∨ j=n → 2≤i+j-n) := by
  unfold allowed at *
  omega

theorem middle_construct (hn : 14≤n) (ha : 2≤i) (hb : i+2≤n) :
    allowed n n ∧ allowed n i ∧ n+i-n=i := by
  unfold allowed; omega

theorem both_construct (hn : 14≤n) :
    allowed n 3 ∧ allowed n (n-2) ∧ 3+(n-2)-n=1 := by
  unfold allowed; omega
end Counts

/- All late-coin bounds are scaled by 2n, where n=7·2^k. -/
def bar (n g i : ℝ) := min (3*n-i) (g*(3*n+i))
def board (n : ℕ) (g b : ℝ) :=
  2*(n:ℝ)≤b ∧ (n:ℝ)+2*n*g≤b ∧
  (∀ i : ℕ, 2≤i → i+2≤n → bar n g i ≤ b) ∧
  (b=2*n ∨ b=n+2*n*g ∨ ∃ i : ℕ,2≤i ∧ i+2≤n ∧ b=bar n g i)

section Window
variable {n : ℕ} {g b : ℝ}
theorem base_only (hn : 14≤n) (hg : (n:ℝ) < (n+1)*g) (hb : board n g b) :
    b=(n:ℝ)+2*n*g := by
  have nn : 14≤(n:ℝ) := by exact_mod_cast hn
  have k : (n:ℝ)-1<n*g := by
    by_cases p : g≤1
    · linarith
    · nlinarith
  rcases hb.2.2.2 with h|h|⟨i,hi,_,h⟩
  · linarith [hb.2.1]
  · exact h
  · have q : 2≤(i:ℝ) := by exact_mod_cast hi
    have p : b≤3*n-i := by rw [h];exact min_le_left _ _
    linarith [hb.2.1]

theorem strict_window (hn : 14≤n) (hb : board n g b) :
    b < max b (bar n g 1) ↔ (n:ℝ)<(n+1)*g ∧ 2*n*g<2*n-1 := by
  rw [lt_max_iff,or_iff_right (lt_irrefl _)]
  constructor
  · intro h
    obtain ⟨a,c⟩ := lt_min_iff.mp h
    constructor <;> linarith [hb.2.1]
  · rintro ⟨a,c⟩
    rw [base_only hn a hb]
    exact lt_min (by linarith) (by linarith)

theorem window_peak (hn : 14≤n) (hb : board n g b) :
    (3*(n:ℝ)+1)*(max b (bar n g 1)-b) ≤ (n:ℝ)-1 := by
  have nn : 14≤(n:ℝ) := by exact_mod_cast hn
  rcases le_or_gt (bar n g 1) b with h|h
  · rw [max_eq_left h]; linarith
  rw [max_eq_right h.le]
  have p : bar n g 1 ≤ 3*n-1 := min_le_left _ _
  have q : bar n g 1 ≤ g*(3*n+1) := min_le_right _ _
  linarith only [mul_le_mul_of_nonneg_left p (show 0≤(n:ℝ)+1 by linarith),
    mul_le_mul_of_nonneg_left q (show 0≤2*(n:ℝ) by linarith),
    mul_le_mul_of_nonneg_left hb.2.1 (show 0≤3*(n:ℝ)+1 by linarith)]

theorem peak_attained (hn : 14≤n) (hb : board n g b)
    (hg : (3*(n:ℝ)+1)*g=3*n-1) :
    (3*(n:ℝ)+1)*(max b (bar n g 1)-b) = (n:ℝ)-1 := by
  have nn : 14≤(n:ℝ) := by exact_mod_cast hn
  have k := congrArg (fun r => (n:ℝ)*r) hg
  have p : (n:ℝ)<(n+1)*g := by
    apply lt_of_mul_lt_mul_left _ (show 0≤3*(n:ℝ)+1 by linarith)
    linarith
  have q : 2*n*g<2*n-1 := by
    apply lt_of_mul_lt_mul_left _ (show 0≤3*(n:ℝ)+1 by linarith)
    linarith
  have u := (strict_window hn hb).mpr ⟨p,q⟩
  have w := (lt_max_iff.mp u).resolve_left (lt_irrefl _)
  rw [max_eq_right w.le,base_only hn p hb,bar,mul_comm g,hg,min_self]
  linarith

/- A nearest interior grid point, no appeal to floating-point rounding. -/
theorem nearest (n : ℕ) (z h : ℝ) (ph : 0<h)
    (lower : 2*h≤z) (upper : z+2*h≤n*h) :
    ∃ i : ℕ, 2≤i ∧ i+2≤n ∧ 2*z-h ≤ 2*i*h ∧ 2*i*h ≤ 2*z+h := by
  induction n with
  | zero => simp only [Nat.cast_zero,zero_mul] at upper; linarith
  | succ n ih =>
    rw [Nat.cast_succ] at upper
    by_cases e : z+2*h≤n*h
    · obtain ⟨i,a,b,c,d⟩ := ih e
      exact ⟨i,a,by omega,c,d⟩
    have hn : 3≤(n:ℝ) := by apply le_of_mul_le_mul_right _ ph;linarith
    have k : 3≤n := by exact_mod_cast hn
    rcases le_or_gt (2*(n:ℝ)*h) (2*z+3*h) with m|m
    · refine ⟨n-1,by omega,by omega,?_⟩
      rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
      constructor <;> linarith
    · have hp : 3<(n:ℝ) := by apply lt_of_mul_lt_mul_right _ ph.le; linarith
      have k2 : 3<n := by exact_mod_cast hp
      refine ⟨n-2,by omega,by omega,?_⟩
      rw [Nat.cast_sub (by omega : 2≤n),Nat.cast_ofNat]
      constructor <;> linarith

theorem thin_gap (hn : 14≤n) (hg : 1/2<g) (he : g<1) (hb : board n g b) :
    6*(n:ℝ)*g - (1+g)*b < 2*g := by
  have nn : 14≤(n:ℝ) := by exact_mod_cast hn
  have p : 0<1+g := by linarith
  have k := mul_le_mul_of_nonneg_left hb.2.1 p.le
  by_cases lo : 2*(1+g)≤3*n*(1-g)
  · by_cases hi : 3*n*(1-g)+2*(1+g)≤n*(1+g)
    · obtain ⟨i,il,iu,r,s⟩ := nearest n _ _ p lo hi
      have t := hb.2.2.1 i il iu
      rcases min_le_iff.mp t with l|l
      · linarith only [mul_le_mul_of_nonneg_left l p.le,s,hg]
      · have gp : 0<g := by linarith
        linarith only [mul_le_mul_of_nonneg_left l p.le,
          mul_le_mul_of_nonneg_left r gp.le,mul_pos gp (sub_pos.mpr he),gp]
    have m := mul_lt_mul_of_pos_right (not_le.mp hi) (sub_pos.mpr he)
    nlinarith only [m,k,hg,sq_nonneg g]
  have m := mul_lt_mul_of_pos_right (not_le.mp lo) (show 0<2*g-1 by linarith)
  nlinarith only [m,k,mul_pos (show 0<g by linarith) (sub_pos.mpr he)]

theorem debt_gap {l m r dl dm dr w : ℝ} (hn : 14≤n) (hg : 1/2<g) (he : g<1)
    (hb : board n g b) (gt : b < 2*n*w) (hl : 0≤dl) (hm : 0≤dm) (hr : 0≤dr)
    (hu : w ≤ 1+(r-m)/2 - 5*(dr+dm)/2)
    (hd : w ≤ g*(1+(m-l)/2) - 3*(dl+dm)/2) :
    2-(r-l)+3*(dl+dm+dr)<2/(n:ℝ) := by
  have nn : 14≤(n:ℝ) := by exact_mod_cast hn
  have gp : 0<g := by linarith
  have p := thin_gap hn hg he hb
  have c : g*(2-(r-l)+3*(dl+dm+dr)) ≤ 6*g-2*(1+g)*w := by
    linarith only [mul_le_mul_of_nonneg_left hu gp.le,hd,
      mul_nonneg gp.le hr,mul_nonneg gp.le hm,hm,mul_nonneg (sub_nonneg.mpr he.le) hl]
  rw [lt_div_iff₀ (by linarith : 0<(n:ℝ))]
  apply lt_of_mul_lt_mul_left _ gp.le
  linarith only [mul_lt_mul_of_pos_left gt (show 0<1+g by linarith),
    mul_le_mul_of_nonneg_left c (show 0≤(n:ℝ) by linarith),p]
end Window

/- Generalization of the parent four-terminal elimination, now parametric in
   the event spectrum and its minimum positive mass. -/
def ticket (n : ℕ) (x : ℝ) := ∃ i : ℕ, allowed n i ∧ x=(i:ℝ)/n
def pure (x : ℝ) := x=0 ∨ x=1
abbrev Z := Fin 4
variable {n : ℕ}
structure Law (n : ℕ) where
  npos : 0<(n:ℝ)
  p : Z → ℝ
  prices : ∀ i, ticket n (p i)
  sum : ∑ i, p i = 1
structure Row (n : ℕ) where
  pos : Law n
  neg : Law n

def avg (f : Z → ℝ) (P : Law n) := ∑ i, P.p i * f i
def bounded (f : Z → ℝ) := ∀ i, -1≤f i ∧ f i≤1
def level (f : Z → ℝ) (L : Row n) := (avg f L.pos + avg f L.neg)/2
def debt (f : Z → ℝ) (L : Row n) := 1 - (avg f L.pos - avg f L.neg)/2
def touches (L : Row n) (i : Z) := 0<L.pos.p i ∨ 0<L.neg.p i
def misses (L : Row n) := ∃ i, ¬ touches L i

section Laws
variable {P Q : Law n} {f : Z→ℝ} {i : Z}
theorem range_p (P : Law n) (i : Z) : 0≤P.p i ∧ P.p i≤1 := by
  obtain ⟨j,hj,a⟩ := P.prices i
  have pos := P.npos
  have k : (j:ℝ)≤n := by exact_mod_cast hj.1
  rw [a]
  exact ⟨by positivity,(div_le_one pos).mpr k⟩

theorem atomic_floor (hi : 0<P.p i) : 2/(n:ℝ) ≤ P.p i := by
  obtain ⟨j,hj,a⟩ := P.prices i
  have pos := P.npos
  rw [a] at hi ⊢
  have k : 2≤j := by
    have hjp : j≠0 := by intro e; rw [e] at hi; simp at hi
    unfold allowed at hj; omega
  exact div_le_div_of_nonneg_right (by exact_mod_cast k) pos.le

theorem some_support (P : Law n) : ∃ i, 0<P.p i := by
  by_contra! hn
  have hz : ∑ i, P.p i ≤ 0 := Finset.sum_nonpos (fun i _ => hn i)
  linarith only [hz,P.sum]

theorem avg_bounds (hf : bounded f) (P : Law n) : -1≤avg f P ∧ avg f P≤1 := by
  have h := Finset.sum_le_sum (s:=Finset.univ)
     (fun i _ => mul_le_mul_of_nonneg_left (hf i).2 (range_p P i).1)
  have k := Finset.sum_le_sum (s:=Finset.univ)
     (fun i _ => mul_le_mul_of_nonneg_left (hf i).1 (range_p P i).1)
  simp only [mul_one,mul_neg,Finset.sum_neg_distrib,P.sum] at h k
  exact ⟨k,h⟩

theorem costs (hf : bounded f) (L : Row n) : -1≤level f L ∧ level f L≤1 ∧ 0≤debt f L := by
  obtain ⟨ep,fp⟩ := avg_bounds hf L.pos
  obtain ⟨en,fn'⟩ := avg_bounds hf L.neg
  unfold level debt
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem overlaps (hf : bounded f) (hp : 0<P.p i) (hq : 0<Q.p i) :
    2/(n:ℝ) ≤ (2-avg f P+avg f Q)/2 := by
  have l : (2/(n:ℝ))*(1-f i) ≤ 1-avg f P := by
    have e := mul_le_mul_of_nonneg_right (atomic_floor hp) (sub_nonneg.mpr (hf i).2)
    apply le_trans e
    have s := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => P.p j*(1-f j))
       (fun j _ => mul_nonneg (range_p P j).1 (sub_nonneg.mpr (hf j).2)) (Finset.mem_univ i)
    unfold avg
    simpa only [mul_sub,mul_one,Finset.sum_sub_distrib,P.sum] using s
  have r : (2/(n:ℝ))*(1+f i) ≤ 1+avg f Q := by
    have e := mul_le_mul_of_nonneg_right (atomic_floor hq)
      (show 0≤1+f i by linarith only [(hf i).1])
    apply le_trans e
    have s := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => Q.p j*(1+f j))
       (fun j _ => mul_nonneg (range_p Q j).1 (by linarith only [(hf j).1])) (Finset.mem_univ i)
    unfold avg
    simpa only [mul_add,mul_one,Finset.sum_add_distrib,Q.sum] using s
  linarith

theorem opposed (hf : bounded f) {L R : Row n} (hl : debt f L<2/(n:ℝ)/3)
    (hr : debt f R<2/(n:ℝ)/3) (hp : 0<L.pos.p i) (hq : 0<R.neg.p i) : False := by
  have k := overlaps hf hp hq
  unfold debt at hl hr
  linarith only [show 0<2/(n:ℝ) from div_pos (by norm_num) L.pos.npos,k,hl,hr,(avg_bounds hf L.neg).1,(avg_bounds hf R.pos).2]

theorem extremes (hf : bounded f) {L R : Row n} (hl : 2-2/(n:ℝ)<level f R-level f L) :
    (∀ i, 0<R.pos.p i → 0<L.pos.p i → False) ∧
    (∀ i, 0<R.neg.p i → 0<L.neg.p i → False) := by
  unfold level at hl
  constructor
  · intro i hp hq
    linarith only [hl,overlaps hf hp hq,(avg_bounds hf R.neg).2,(avg_bounds hf L.neg).1]
  · intro i hp hq
    linarith only [hl,overlaps hf hp hq,(avg_bounds hf R.pos).2,(avg_bounds hf L.pos).1]

theorem one_atom (P : Law n) (f : Z→ℝ) (a : Z) (h : ∀ i, 0<P.p i → i=a) :
    avg f P = f a := by
  have e : ∀ i, P.p i * f i = P.p i * f a := by
    intro i
    by_cases hi : 0<P.p i
    · rw [h _ hi]
    · rw [le_antisymm (not_lt.mp hi) (range_p P i).1,zero_mul,zero_mul]
  unfold avg
  simp_rw [e]
  rw [← Finset.sum_mul,P.sum,one_mul]

theorem two_atoms (P : Law n) (f : Z→ℝ) (a c : Z)
    (h : ∀ i, 0<P.p i → i=a ∨ i=c) :
    avg f P = f c + P.p a*(f a-f c) := by
  have e : ∑ i,P.p i*(f i-f c) = P.p a*(f a-f c) := by
    refine Finset.sum_eq_single a ?_ (fun he => False.elim (he (Finset.mem_univ a)))
    intro b _ hne
    by_cases hb : 0<P.p b
    · rw [(h b hb).resolve_left hne,sub_self,mul_zero]
    · rw [le_antisymm (not_lt.mp hb) (range_p P b).1,zero_mul]
  simp_rw [mul_sub] at e
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,P.sum,one_mul] at e
  unfold avg
  linarith
end Laws

/- The four-word reduction is stated for arbitrary real report pairs. -/
def crisp (L : Row n) := (∀ i, pure (L.pos.p i)) ∧ (∀ i, pure (L.neg.p i))
section Rigidity
variable {u v : Z → ℝ} {L M R : Row n} {g w : ℝ}
theorem missing_other (P : Law n) (a c : Z)
    (h : ∀ i, 0<P.p i → i=a ∨ i=c) (hp : ¬ 0<P.p c) : pure (P.p a) := by
  have k (i : Z) (hi : 0<P.p i) : i=a := by
    rcases h i hi with e|e
    · exact e
    · rw [e] at hi; exact False.elim (hp hi)
  have e : ∑ i, P.p i = P.p a := by
    apply Finset.sum_eq_single a
    · intro i _ ne
      exact le_antisymm (not_lt.mp (fun h' => ne (k i h'))) (range_p P i).1
    · exact fun he => False.elim (he (Finset.mem_univ a))
  exact Or.inr (e.symm.trans P.sum)

theorem four_cover {a b c d : Z} (h₁ : a≠b) (h₂ : a≠c) (h₃ : a≠d)
    (h₄ : b≠c) (h₅ : b≠d) (h₆ : c≠d) (i : Z) :
    i=a ∨ i=b ∨ i=c ∨ i=d := by
  unfold Z at *
  omega

theorem footprint (hu : bounded u) (hv : bounded v)
    (hr : 2-2/(n:ℝ)<level u R-level u L) (hl : debt v L<2/(n:ℝ)/3)
    (hm : debt v M<2/(n:ℝ)/3) (hh : debt v R<2/(n:ℝ)/3) :
    ∃ x y : ℝ, ticket n x ∧ ticket n y ∧ level u M-level u L ≤ x+y ∧
      level u R-level u M ≤ 2-(x+y) ∧ (misses M → pure x ∨ pure y) ∧
      (crisp M → pure x ∧ pure y) := by
  obtain ⟨a,ha⟩ := some_support R.pos
  obtain ⟨b,hb⟩ := some_support R.neg
  obtain ⟨c,hc⟩ := some_support L.pos
  obtain ⟨d,hd⟩ := some_support L.neg
  obtain ⟨ep,en⟩ := extremes hu hr
  have h1 : a≠b := by intro e; rw [e] at ha; exact opposed hv hh hh ha hb
  have h2 : a≠c := by intro e; rw [e] at ha; exact ep _ ha hc
  have h3 : a≠d := by intro e; rw [e] at ha; exact opposed hv hh hl ha hd
  have h4 : b≠c := by intro e; rw [e] at hb; exact opposed hv hl hh hc hb
  have h5 : b≠d := by intro e; rw [e] at hb; exact en _ hb hd
  have h6 : c≠d := by intro e; rw [e] at hc; exact opposed hv hl hl hc hd
  have all := four_cover h1 h2 h3 h4 h5 h6
  have rpm (P : Row n) (hp : debt v P<2/(n:ℝ)/3) (i : Z) (hi : 0<P.pos.p i) : i=a ∨ i=c := by
    rcases all i with e|e|e|e
    · exact Or.inl e
    · subst i; exact False.elim (opposed hv hp hh hi hb)
    · exact Or.inr e
    · subst i; exact False.elim (opposed hv hp hl hi hd)
  have rnm (P : Row n) (hp : debt v P<2/(n:ℝ)/3) (i : Z) (hi : 0<P.neg.p i) : i=b ∨ i=d := by
    rcases all i with e|e|e|e
    · subst i; exact False.elim (opposed hv hh hp ha hi)
    · exact Or.inl e
    · subst i; exact False.elim (opposed hv hl hp hc hi)
    · exact Or.inr e
  have rp : avg u R.pos = u a := by
    apply one_atom
    intro i hi
    exact (rpm R hh i hi).resolve_right (fun e => ep _ (e ▸ hi) hc)
  have rn : avg u R.neg = u b := by
    apply one_atom
    intro i hi
    exact (rnm R hh i hi).resolve_right (fun e => en _ (e ▸ hi) hd)
  have lp : avg u L.pos = u c := by
    apply one_atom
    intro i hi
    exact (rpm L hl i hi).resolve_left (fun e => ep _ ha (e ▸ hi))
  have ln : avg u L.neg = u d := by
    apply one_atom
    intro i hi
    exact (rnm L hl i hi).resolve_left (fun e => en _ hb (e ▸ hi))
  have mp := two_atoms M.pos u a c (rpm M hm)
  have mn := two_atoms M.neg u b d (rnm M hm)
  refine ⟨M.pos.p a,M.neg.p b,M.pos.prices a,M.neg.prices b,?_,?_,?_,?_⟩
  · unfold level
    rw [lp,ln,mp,mn]
    nlinarith only [mul_le_mul_of_nonneg_left
       (show u a-u c≤2 by linarith only [(hu a).2,(hu c).1]) (range_p M.pos a).1,
       mul_le_mul_of_nonneg_left
       (show u b-u d≤2 by linarith only [(hu b).2,(hu d).1]) (range_p M.neg b).1]
  · unfold level
    rw [rp,rn,mp,mn]
    nlinarith only [mul_le_mul_of_nonneg_left
       (show u a-u c≤2 by linarith only [(hu a).2,(hu c).1]) (sub_nonneg.mpr (range_p M.pos a).2),
       mul_le_mul_of_nonneg_left
       (show u b-u d≤2 by linarith only [(hu b).2,(hu d).1]) (sub_nonneg.mpr (range_p M.neg b).2)]
  · rintro ⟨i,hi⟩
    rcases all i with rfl|rfl|rfl|rfl
    · exact Or.inl (Or.inl (le_antisymm (not_lt.mp (fun z => hi (Or.inl z))) (range_p _ _).1))
    · exact Or.inr (Or.inl (le_antisymm (not_lt.mp (fun z => hi (Or.inr z))) (range_p _ _).1))
    · exact Or.inl (missing_other _ _ _ (rpm M hm) (fun z => hi (Or.inl z)))
    · exact Or.inr (missing_other _ _ _ (rnm M hm) (fun z => hi (Or.inr z)))
  · intro h
    exact ⟨h.1 a,h.2 b⟩


variable {b : ℝ}
theorem pure_index {i : ℕ} (pn : 0<(n:ℝ)) (h : pure ((i:ℝ)/n)) : i=0 ∨ i=n := by
  rcases h with h|h
  · left
    have q := (div_eq_iff pn.ne').mp h
    simp at q; exact q
  · right
    have q := (div_eq_iff pn.ne').mp h
    rw [one_mul] at q
    exact_mod_cast q

theorem from_footprint {i j : ℕ} (pn : 0<(n:ℝ)) (hg : 1/2<g) (he : g<1)
    (hb : board n g b) (ha : b<2*n*w) (pi : allowed n i) (pj : allowed n j)
    (hu : w≤1+(2-((i:ℝ)/n+j/n))/2) (hd : w≤g*(1+((i:ℝ)/n+j/n)/2)) :
    2*n*w ≤ bar n g 1 ∧ ¬ pure ((i:ℝ)/n) ∧ ¬ pure ((j:ℝ)/n) := by
  have e : (i:ℝ)/n+j/n=((i:ℝ)+j)/n := (add_div _ _ _).symm
  have gp : 0<g := by linarith
  have gt : 1/2+g<w := by
    apply lt_of_mul_lt_mul_left _ (show 0≤2*(n:ℝ) by positivity)
    linarith [hb.2.1]
  have lo : 1<((i:ℝ)+j)/n := by
    rw [e] at hd
    by_contra! q
    linarith [mul_le_mul_of_nonneg_left q gp.le]
  have hi : ((i:ℝ)+j)/n<2 := by rw [e] at hu;linarith
  rw [one_lt_div pn] at lo
  rw [div_lt_iff₀ pn,two_mul] at hi
  have l : n<i+j := by exact_mod_cast lo
  have t : i+j<n+n := by exact_mod_cast hi
  obtain ⟨x,y,z⟩ := middle_prices pi pj l t
  have val : 2*n*w ≤ bar n g (i+j-n:ℕ) := by
    unfold bar
    rw [Nat.cast_sub l.le, Nat.cast_add]
    have ex : (i:ℝ)/n*(n:ℝ)=i := div_mul_cancel₀ _ pn.ne'
    have ey : (j:ℝ)/n*(n:ℝ)=j := div_mul_cancel₀ _ pn.ne'
    apply le_min
    · linarith only [ex,ey,mul_le_mul_of_nonneg_right hu pn.le]
    · linarith only [mul_le_mul_of_nonneg_right hd pn.le,
        congrArg (fun r => g*r) ex,congrArg (fun r => g*r) ey]
  have bot : ¬ 2≤i+j-n := fun p => not_lt_of_ge (val.trans (hb.2.2.1 _ p y)) ha
  have eq : i+j-n=1 := by omega
  rw [eq,Nat.cast_one] at val
  exact ⟨val,fun u => bot (z (Or.inl (pure_index pn u))),
    fun u => bot (z (Or.inr (pure_index pn u)))⟩

/-- Input: the two forced payoff inequalities, arbitrary reports and
    joint sign/word rows. Output: both scaled upper frontiers. -/
theorem terminal_frontier (hn : 14≤n) (hg : 1/2<g) (he : g<1)
    (hb : board n g b) (hu : bounded u) (hv : bounded v)
    (hp : w ≤ 1+(level u R-level u M)/2 - 5*(debt v R+debt v M)/2)
    (hd : w ≤ g*(1+(level u M-level u L)/2) - 3*(debt v L+debt v M)/2) :
    2*n*w ≤ max b (bar n g 1) ∧ (misses M → 2*n*w≤b) := by
  rcases le_or_gt (2*n*w) b with h|h
  · exact ⟨h.trans (le_max_left _ _),fun _=>h⟩
  have dl := (costs hv L).2.2
  have dm := (costs hv M).2.2
  have dr := (costs hv R).2.2
  have k := debt_gap hn hg he hb h dl dm dr hp hd
  have lr := (costs hu L).1
  have rr := (costs hu R).2.1
  obtain ⟨x,y,⟨i,pi,rfl⟩,⟨j,pj,rfl⟩,ml,rm,miss,_⟩ :=
    footprint (L:=L) (M:=M) (R:=R) hu hv
      (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨u',na,nb⟩ := from_footprint M.pos.npos hg he hb h pi pj (by linarith)
    (by linarith [mul_le_mul_of_nonneg_left ml (show 0≤g by linarith)])
  exact ⟨u'.trans (le_max_right _ _),fun t => False.elim ((miss t).elim na nb)⟩
end Rigidity

/- A local finite probability kernel cannot exceed its largest legal component.
   Only the initial HC step allows per-(h,c) component selection. -/
def mean {I : Type} [Fintype I] (p f : I→ℝ) := ∑ i,p i*f i
section Private
variable {I : Type} [Fintype I] {p : I→ℝ} {w : ℝ}

theorem local_component (f : I→ℝ) (np : ∀ i, 0 ≤ p i) (ep : ∑ i,p i=1)
    (h : w ≤ mean p f) : ∃ i, 0<p i ∧ w ≤ f i := by
  by_contra! bad
  have pos : ∃ i, 0<p i := by
    by_contra! hn
    have : ∑ i,p i ≤ 0 := Finset.sum_nonpos (fun i _ => hn i)
    linarith
  obtain ⟨j,k⟩ := pos
  have strict : ∑ i,p i*f i < ∑ i,p i*w := by
    apply Finset.sum_lt_sum
    · intro i _
      rcases (np i).eq_or_lt with e|lt
      · simp [←e]
      exact mul_le_mul_of_nonneg_left (bad i lt).le lt.le
    · exact ⟨j,Finset.mem_univ j,mul_lt_mul_of_pos_left (bad j k) k⟩
  rw [←Finset.sum_mul,ep,one_mul] at strict
  exact (not_lt_of_ge h) strict

theorem HC_purify {S : Type} (p f : S → I → ℝ) (np : ∀ s i, 0≤p s i)
    (ep : ∀ s, ∑ i,p s i=1) (h : ∀ s, w ≤ mean (p s) (f s)) :
    ∃ e : S→I, ∀ s, 0<p s (e s) ∧ w≤f s (e s) := by
  have k (s : S) := local_component (f s) (np s) (ep s) (h s)
  exact ⟨fun s => Classical.choose (k s),fun s => Classical.choose_spec (k s)⟩

theorem affine_mean (p f g : I→ℝ) (a b : ℝ) :
    mean p (fun i => a*f i+b*g i) = a*mean p f+b*mean p g := by
  unfold mean
  rw [Finset.mul_sum, Finset.mul_sum, ←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem paired_component (a b f g : I→ℝ) (na : ∀ i,0≤a i) (nb : ∀ i,0≤b i)
    (ea : ∑ i,a i=1) (eb : ∑ i,b i=1) (h : w ≤ (mean a f+mean b g)/2) :
    (∃ i,0<a i ∧ w ≤ f i) ∨ (∃ i,0<b i ∧ w ≤ g i) := by
  rcases le_or_gt w (mean a f) with u|u
  · exact Or.inl (local_component _ na ea u)
  · exact Or.inr (local_component _ nb eb (by linarith))

theorem opposite_pair (g f d e : ℝ) (hg : 0≤g) (he : g<1)
    (hd : 0≤d) (hz : 0≤e) :
    ((1+g)/2*(f-(4+1)*d)+(1-g)/2*(-f-(4-1)*d) ≤ g*f-3*d) ∧
    ((1+g)/2*(f-(4-1)*e)+(1-g)/2*(-f-(4+1)*e) ≤ g*f-3*e) := by
  constructor <;> nlinarith

theorem adverse_branch (g f d : ℝ) (hg : 0≤g) (he : g<1)
    (hd : 0≤d) (hw : 1<w) (ha : w≤g*f-3*d) : 1<f := by
  by_contra! hu
  nlinarith

theorem paired_caps (x u v : ℝ) (hu : u≤1+x) (hv : v≤1-x) : u+v≤2 := by
  linarith

theorem H_no_mix (a b fp fm : I→ℝ) (na : ∀ i,0≤a i) (nb : ∀ i,0≤b i)
    (ea : ∑ i,a i=1) (eb : ∑ i,b i=1) (hp : 2*w ≤ mean a fp)
    (hm : 2*w ≤ mean b fm) (sing : ∀ i j,2<fp i → 2<fm j → i=j)
    (same : ∀ i, fp i+fm i≤4) : w≤1 := by
  by_contra! gt
  obtain ⟨i,_,x⟩ := local_component _ na ea hp
  obtain ⟨j,_,y⟩ := local_component _ nb eb hm
  have k := sing i j (by linarith) (by linarith)
  subst j
  linarith [same i]
end Private

/- One h retained at a merged address. The three support scores are linear
   objectives, so fresh local mixing does not affect this dual certificate. -/
def upperA (g : ℝ) := max 1 (1/2+g)
def weighted (a b u v : ℝ) := a*(u-1)+b*(v-1)
def Hcost (g x : ℝ) := g*x*(1-x)-2*((1-g)/2)^2

theorem common_h_vertices (g x : ℝ) (hp : 0≤g) (hx : 0≤x) (hy : x≤1/2) :
    let p := (1+g)/2
    let q := (1-g)/2
    let a := p*(1-x)
    let b := q*(1+x)
    a+b=1-g*x ∧
    weighted (p*a) (q*b) (1+x) (x-1) = Hcost g x ∧
    weighted (p*a) (q*b) (-x) (2-x) ≤ 0 ∧
    weighted (q*a) (p*b) (1+x) (x-1) = -2*p*q ∧
    weighted (q*a) (p*b) (-x) (2-x) = 0 := by
  dsimp [weighted,Hcost]
  refine ⟨by ring,by ring,?_,by ring,by ring⟩
  have h : 0≤1-x^2 := by nlinarith
  nlinarith only [mul_nonneg hp h]

theorem common_h_ceiling {g x w : ℝ} (hg : 0≤g) (he : g<1)
    (hy : x≤1/2) (h : (1-g*x)*(w-1)≤max 0 (Hcost g x)) :
    w ≤ upperA g := by
  have p : 0 < 1-g*x := by nlinarith
  have k : Hcost g x ≤ (1-g/2)*(g-1/2) := by
    unfold Hcost
    nlinarith only [mul_nonneg hg (sq_nonneg (x-1/2))]
  by_contra! gt
  unfold upperA at gt
  obtain ⟨a,b⟩ := max_lt_iff.mp gt
  rcases le_max_iff.mp h with t|t
  · nlinarith [mul_pos p (sub_pos.mpr a)]
  · nlinarith [mul_pos (show 0<1-g/2 by linarith) (sub_pos.mpr b),
      mul_nonneg (mul_nonneg hg (sub_nonneg.mpr hy)) (sub_nonneg.mpr a.le)]

/- An extra shared bit is a separate resource. x,y are the two
   directional half-widths; singletons gain at most 1+x, 1+y. -/
section Carry
variable {g x y w : ℝ}
theorem widths (hg : 2/3≤g) (ha : 1+g/2<w)
    (hx : w≤1+x) (hy : w≤1+y) : 1<g+x ∧ 1<g+y := by
  constructor <;> linarith

theorem keep_h (hg : 2/3≤g) (hk : 1<g+x) (hp : y≤1) :
    max 1 (max (g+x) (y-g)) ≤ g+x := by
  rw [max_le_iff,max_le_iff];exact ⟨hk.le,le_rfl,by linarith⟩

theorem carry_ceiling (hg : 2/3≤g) (he : g<1) (sum : x+y≤1)
    (hx : 0≤x) (hy : 0≤y)
    (collision : w≤2+(1+x)+(1+y) ∨ w≤(g+x)+(g+y)+(1+x)+(1+y) ∨
                 w≤2*g*(1+x)+2*(1+y) ∨ w≤2*g*(1+y)+2*(1+x)) :
    w≤4*(1+g/2) := by
  rcases collision with h|h|h|h
  · linarith
  · linarith
  · nlinarith
  · nlinarith

theorem carry_witness (g : ℝ) :
    ((1+g)/2*(3/2)+(1-g)/2*(-1/2)+3/2)/2 = 1+g/2 := by ring

theorem highlighted :
    (6-(5/4:ℝ))/20=19/80 ∧ (6-(9/7:ℝ))/20=33/140 ∧
    (6-(1+(3/4:ℝ)/2))/20=37/160 ∧
    (19/80:ℝ)-33/140=1/560 ∧ (33/140:ℝ)-37/160=1/224 := by
  norm_num
end Carry

end ActiveCoins
end
#print axioms ActiveCoins.root_expand
#print axioms ActiveCoins.moments
#print axioms ActiveCoins.seven_bound
#print axioms ActiveCoins.one_center
#print axioms ActiveCoins.not_one
#print axioms ActiveCoins.reverse_seven
#print axioms ActiveCoins.complement_count
#print axioms ActiveCoins.mask_necessary
#print axioms ActiveCoins.concatenate
#print axioms ActiveCoins.half_base
#print axioms ActiveCoins.base
#print axioms ActiveCoins.split
#print axioms ActiveCoins.size
#print axioms ActiveCoins.spectrum
#print axioms ActiveCoins.middle_prices
#print axioms ActiveCoins.middle_construct
#print axioms ActiveCoins.both_construct
#print axioms ActiveCoins.base_only
#print axioms ActiveCoins.strict_window
#print axioms ActiveCoins.window_peak
#print axioms ActiveCoins.peak_attained
#print axioms ActiveCoins.nearest
#print axioms ActiveCoins.thin_gap
#print axioms ActiveCoins.debt_gap
#print axioms ActiveCoins.range_p
#print axioms ActiveCoins.atomic_floor
#print axioms ActiveCoins.some_support
#print axioms ActiveCoins.avg_bounds
#print axioms ActiveCoins.costs
#print axioms ActiveCoins.overlaps
#print axioms ActiveCoins.opposed
#print axioms ActiveCoins.extremes
#print axioms ActiveCoins.one_atom
#print axioms ActiveCoins.two_atoms
#print axioms ActiveCoins.missing_other
#print axioms ActiveCoins.four_cover
#print axioms ActiveCoins.footprint
#print axioms ActiveCoins.pure_index
#print axioms ActiveCoins.from_footprint
#print axioms ActiveCoins.terminal_frontier
#print axioms ActiveCoins.local_component
#print axioms ActiveCoins.HC_purify
#print axioms ActiveCoins.affine_mean
#print axioms ActiveCoins.paired_component
#print axioms ActiveCoins.opposite_pair
#print axioms ActiveCoins.adverse_branch
#print axioms ActiveCoins.paired_caps
#print axioms ActiveCoins.H_no_mix
#print axioms ActiveCoins.common_h_vertices
#print axioms ActiveCoins.common_h_ceiling
#print axioms ActiveCoins.widths
#print axioms ActiveCoins.keep_h
#print axioms ActiveCoins.carry_ceiling
#print axioms ActiveCoins.carry_witness
#print axioms ActiveCoins.highlighted
