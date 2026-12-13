import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace ActiveFlip

/- Exact folded-audit gain curves. -/
def A (g : ℝ) := max 1 (1/2+g)
def raw (g : ℝ) := 3*g/(1+g)
def B (g : ℝ) := max 1 (raw g)
def G (g t : ℝ) := min ((3-t)/2) (g*(3+t)/2)
def narrow (g : ℝ) := max (A g) (max (G g (2/7)) (G g (5/7)))
def wide (g : ℝ) := max (narrow g) (G g (3/7))
def risk (w : ℝ) := (6-w)/20

section Curves
variable {g t w : ℝ}
theorem competitive (hg : 1/2 < g) (he : g < 1) : A g < raw g := by
  have pos : 0 < 1+g := by linarith
  unfold A raw
  rw [max_lt_iff,lt_div_iff₀ pos,lt_div_iff₀ pos]
  constructor
  · linarith
  · nlinarith [mul_pos (sub_pos.mpr hg) (sub_pos.mpr he)]

theorem quiet (hg : 0 ≤ g) (he : g ≤ 1/2) : A g=1 ∧ B g=1 := by
  unfold A B raw
  constructor
  · exact max_eq_left (by linarith)
  · apply max_eq_left
    rw [div_le_iff₀ (by linarith : 0 < 1+g)]
    linarith

theorem balanced (hg : 1/2 < g) (he : g < 1) :
    let t := 3*(1-g)/(1+g)
    0 < t ∧ t < 1 ∧ G g t = B g := by
  have pos : 0 < 1+g := by linarith
  dsimp
  refine ⟨div_pos (by linarith) pos, ?_, ?_⟩
  · rw [div_lt_iff₀ pos]
    linarith
  have hr := competitive hg he
  have hw : 1 ≤ raw g := (le_max_left _ _).trans hr.le
  unfold G B
  rw [max_eq_right hw]
  unfold raw
  have hl : (3-3*(1-g)/(1+g))/2 = 3*g/(1+g) := by field_simp; ring
  have hk : g*(3+3*(1-g)/(1+g))/2 = 3*g/(1+g) := by field_simp; ring
  rw [hl,hk,min_self]

theorem level_bound (hg : 0 ≤ g) : G g t ≤ raw g := by
  have p := min_le_left ((3-t)/2) (g*(3+t)/2)
  have n := min_le_right ((3-t)/2) (g*(3+t)/2)
  unfold raw G
  rw [le_div_iff₀ (by linarith : 0<1+g)]
  nlinarith [mul_le_mul_of_nonneg_left p hg]

theorem level_equality (hg : 0 < g) :
    raw g ≤ G g t ↔ g*(3+t)=3-t := by
  have hp : 0 < 1+g := by linarith
  unfold raw G
  rw [le_min_iff,div_le_iff₀ hp,div_le_iff₀ hp]
  constructor
  · rintro ⟨h,k⟩
    have e := (mul_le_mul_iff_right₀ hg).mp
      (show g * 3 ≤ g * ((3+t)/2*(1+g)) by linarith)
    linarith
  · intro e
    constructor <;> nlinarith [congrArg (fun x => g*x) e]

theorem exact_free_hits (hg : 1/2 < g) (he : g<1) :
    B g ≤ wide g ↔ g = 8/13 ∨ g = 3/4 ∨ g = 19/23 := by
  have h := competitive hg he
  have hl : 1 ≤ raw g := (le_max_left _ _).trans h.le
  have hp : 0 < g := by linarith
  unfold B wide narrow
  rw [max_eq_right hl]
  simp only [le_max_iff,level_equality hp,not_le.mpr h,false_or]
  constructor
  · rintro ((a|a)|a)
    · right; right; linarith
    · left; linarith
    · right; left; linarith
  · rintro (rfl|rfl|rfl) <;> norm_num

theorem exact_local_hits (hg : 1/2 < g) (he : g<1) :
    B g ≤ narrow g ↔ g = 8/13 ∨ g = 19/23 := by
  have h := competitive hg he
  have hl : 1 ≤ raw g := (le_max_left _ _).trans h.le
  have hp : 0 < g := by linarith
  unfold B narrow
  rw [max_eq_right hl]
  simp only [le_max_iff,level_equality hp,not_le.mpr h,false_or]
  constructor
  · rintro (a|a)
    · right; linarith
    · left; linarith
  · rintro (rfl|rfl) <;> norm_num

theorem window : narrow g < wide g ↔ 7/10 < g ∧ g < 18/23 := by
  unfold wide
  rw [lt_max_iff,or_iff_right (lt_irrefl _)]
  unfold narrow A G
  constructor
  · intro h
    obtain ⟨h0,h1⟩ := max_lt_iff.mp h
    have l := (max_lt_iff.mp h0).2
    have u := (max_lt_iff.mp h1).1
    have h2 := (lt_min_iff.mp l).2
    have h3 := (lt_min_iff.mp u).1
    rcases min_lt_iff.mp h3 with a|a <;> constructor <;> linarith
  · rintro ⟨hl,hr⟩
    apply max_lt_iff.mpr
    constructor
    · rw [max_lt_iff,lt_min_iff,lt_min_iff]
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
    · apply max_lt_iff.mpr
      constructor
      · apply lt_of_le_of_lt (min_le_right _ _)
        rw [lt_min_iff]
        constructor <;> linarith
      · apply lt_of_le_of_lt (min_le_left _ _)
        rw [lt_min_iff]
        constructor <;> linarith

theorem peak : risk (narrow g) - risk (wide g) ≤ 1/560 := by
  have h : 1/2+g ≤ narrow g := (le_max_right _ _).trans (le_max_left _ _)
  unfold risk wide
  rcases le_total (G g (3/7)) (narrow g) with a|a
  · rw [max_eq_left a]
    linarith
  rw [max_eq_right a]
  have l : G g (3/7) ≤ (3-3/7)/2 := min_le_left _ _
  have u : G g (3/7) ≤ g*(3+3/7)/2 := min_le_right _ _
  linarith

theorem peak_unique : risk (narrow g) - risk (wide g) = 1/560 ↔ g=3/4 := by
  constructor
  · intro e
    have h : 1/2+g ≤ narrow g := (le_max_right _ _).trans (le_max_left _ _)
    unfold risk wide at e
    rcases le_total (G g (3/7)) (narrow g) with a|a
    · rw [max_eq_left a] at e
      linarith
    rw [max_eq_right a] at e
    have l : G g (3/7) ≤ (3-3/7)/2 := min_le_left _ _
    have u : G g (3/7) ≤ g*(3+3/7)/2 := min_le_right _ _
    linarith
  · rintro rfl
    norm_num [risk,wide,narrow,A,G,max_def,min_def]

theorem highlighted : risk (narrow (3/4)) = 19/80 ∧ risk (wide (3/4)) = 33/140 ∧
    risk (B (3/4)) = 33/140 := by
  norm_num [risk,wide,narrow,A,B,raw,G,max_def,min_def]
end Curves

/- Graded bounds before any restriction to corner reports. -/
def price (p : ℝ) : Prop := p=0 ∨ p=2/7 ∨ p=5/7 ∨ p=1
def pure (p : ℝ) : Prop := p=0 ∨ p=1

section Deficits
variable {l m r dl dm dr g w a b : ℝ}
theorem strong_pair (hg : 1/2<g) (he : g<1) (ha : w>A g)
    (h1 : a ≤ 2) (h2 : -b ≤2) (h : w≤g*(a-b)/2) :
    1<a ∧ b< -1 := by
  have q : 1/2+g<w := lt_of_le_of_lt (le_max_right _ _) ha
  have u : 0<g := by linarith
  have hd : 3<a-b := by
    by_contra! hle
    nlinarith [mul_le_mul_of_nonneg_left hle u.le]
  constructor <;> linarith

theorem slack (hg : 1/2<g) (he : g<1) (ha : w>A g)
    (hl : 0≤dl) (hm : 0≤dm) (hr : 0≤dr)
    (hu : w ≤ 1+(r-m)/2 - 5*(dr+dm)/2)
    (hd : w ≤ g*(1+(m-l)/2) - 3*(dl+dm)/2) :
    2-(r-l)+3*(dl+dm+dr)<2/7 := by
  have q : 1/2+g<w := lt_of_le_of_lt (le_max_right _ _) ha
  have u : 0<g := by linarith
  have mult := mul_lt_mul_of_pos_left (q.trans_le hu) u
  have cert : 0<2*g^2-19*g/7+1 := by nlinarith [sq_nonneg (28*g-19)]
  apply lt_of_mul_lt_mul_left _ u.le
  nlinarith only [mult,cert,q.trans_le hd,
     mul_nonneg u.le hr,mul_nonneg u.le hm,hm,
     mul_nonneg (sub_nonneg.mpr he.le) hl]

theorem simple_level (hg : 1/2<g) (he : g<1) (ha : w>A g)
    (hu : w≤1+(r-m)/2) (hd : w≤g*(1+(m-l)/2))
    (hm : m-l≤a+b) (hr : r-m≤2-(a+b)) :
    1 < a+b ∧ a+b<2 ∧ w≤G g (a+b-1) := by
  have q : 1/2+g<w := lt_of_le_of_lt (le_max_right _ _) ha
  have u : 0<g := by linarith
  have mul := mul_le_mul_of_nonneg_left hm u.le
  refine ⟨?_,?_,le_min ?_ ?_⟩
  · by_contra! hle
    nlinarith [mul_le_mul_of_nonneg_left hle u.le]
  · linarith
  · linarith
  · nlinarith

theorem price_sum (a b : ℝ) (ha : price a) (hb : price b) (hl : 1<a+b) (hh : a+b<2) :
    a+b-1=2/7 ∨ a+b-1=5/7 ∨ (a+b-1=3/7 ∧ ¬pure a ∧ ¬pure b) := by
  rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;>
    norm_num [pure] at *

theorem bounded_gain (ha : price a) (hb : price b) (hl : 1<a+b) (hh : a+b<2)
    (h : w ≤ G g (a+b-1)) :
    w ≤ wide g ∧ (pure a ∨ pure b → w ≤ narrow g) := by
  have hw : narrow g ≤ wide g := le_max_left _ _
  have hs : max (G g (2/7)) (G g (5/7)) ≤ narrow g := le_max_right _ _
  rcases price_sum a b ha hb hl hh with e|e|⟨e,na,nb⟩
  · rw [e] at h
    have q := h.trans ((le_max_left _ _).trans hs)
    exact ⟨q.trans hw,fun _=>q⟩
  · rw [e] at h
    have q := h.trans ((le_max_right _ _).trans hs)
    exact ⟨q.trans hw,fun _=>q⟩
  · rw [e] at h
    exact ⟨h.trans (le_max_right _ _),fun p => False.elim (p.elim na nb)⟩

theorem pure_impossible (ha : pure a) (hb : pure b) (hl : 1<a+b) (hh : a+b<2) :
    False := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num at *
end Deficits

abbrev Z := Fin 4
structure Law where
  p : Z → ℝ
  prices : ∀ i, price (p i)
  sum : ∑ i, p i = 1
structure Row where
  pos : Law
  neg : Law

def avg (f : Z → ℝ) (P : Law) := ∑ i, P.p i * f i
def bounded (f : Z → ℝ) := ∀ i, -1≤f i ∧ f i≤1
def level (f : Z → ℝ) (L : Row) := (avg f L.pos + avg f L.neg)/2
def debt (f : Z → ℝ) (L : Row) := 1 - (avg f L.pos - avg f L.neg)/2
def touches (L : Row) (i : Z) := 0<L.pos.p i ∨ 0<L.neg.p i
def misses (L : Row) := ∃ i, ¬ touches L i

section Laws
variable {P Q : Law} {f : Z→ℝ} {i : Z}
theorem range_p (P : Law) (i : Z) : 0≤P.p i ∧ P.p i≤1 := by
  rcases P.prices i with h|h|h|h <;> rw [h] <;> norm_num

theorem atomic_floor (hi : 0<P.p i) : 2/7 ≤ P.p i := by
  rcases P.prices i with h|h|h|h <;> linarith

theorem some_support (P : Law) : ∃ i, 0<P.p i := by
  by_contra! hn
  have hz : ∑ i, P.p i ≤ 0 := Finset.sum_nonpos (fun i _ => hn i)
  linarith only [hz,P.sum]

theorem avg_bounds (hf : bounded f) (P : Law) : -1≤avg f P ∧ avg f P≤1 := by
  have h := Finset.sum_le_sum (s:=Finset.univ)
     (fun i _ => mul_le_mul_of_nonneg_left (hf i).2 (range_p P i).1)
  have k := Finset.sum_le_sum (s:=Finset.univ)
     (fun i _ => mul_le_mul_of_nonneg_left (hf i).1 (range_p P i).1)
  simp only [mul_one,mul_neg,Finset.sum_neg_distrib,P.sum] at h k
  exact ⟨k,h⟩

theorem costs (hf : bounded f) (L : Row) : -1≤level f L ∧ level f L≤1 ∧ 0≤debt f L := by
  obtain ⟨ep,fp⟩ := avg_bounds hf L.pos
  obtain ⟨en,fn'⟩ := avg_bounds hf L.neg
  unfold level debt
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem overlaps (hf : bounded f) (hp : 0<P.p i) (hq : 0<Q.p i) :
    2/7 ≤ (2-avg f P+avg f Q)/2 := by
  have l : (2/7)*(1-f i) ≤ 1-avg f P := by
    have e := mul_le_mul_of_nonneg_right (atomic_floor hp) (sub_nonneg.mpr (hf i).2)
    apply le_trans e
    have s := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => P.p j*(1-f j))
       (fun j _ => mul_nonneg (range_p P j).1 (sub_nonneg.mpr (hf j).2)) (Finset.mem_univ i)
    unfold avg
    simpa only [mul_sub,mul_one,Finset.sum_sub_distrib,P.sum] using s
  have r : (2/7)*(1+f i) ≤ 1+avg f Q := by
    have e := mul_le_mul_of_nonneg_right (atomic_floor hq)
      (show 0≤1+f i by linarith only [(hf i).1])
    apply le_trans e
    have s := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => Q.p j*(1+f j))
       (fun j _ => mul_nonneg (range_p Q j).1 (by linarith only [(hf j).1])) (Finset.mem_univ i)
    unfold avg
    simpa only [mul_add,mul_one,Finset.sum_add_distrib,Q.sum] using s
  linarith

theorem opposed (hf : bounded f) {L R : Row} (hl : debt f L<2/21)
    (hr : debt f R<2/21) (hp : 0<L.pos.p i) (hq : 0<R.neg.p i) : False := by
  have k := overlaps hf hp hq
  unfold debt at hl hr
  linarith only [k,hl,hr,(avg_bounds hf L.neg).1,(avg_bounds hf R.pos).2]

theorem extremes (hf : bounded f) {L R : Row} (hl : 12/7<level f R-level f L) :
    (∀ i, 0<R.pos.p i → 0<L.pos.p i → False) ∧
    (∀ i, 0<R.neg.p i → 0<L.neg.p i → False) := by
  unfold level at hl
  constructor
  · intro i hp hq
    linarith only [hl,overlaps hf hp hq,(avg_bounds hf R.neg).2,(avg_bounds hf L.neg).1]
  · intro i hp hq
    linarith only [hl,overlaps hf hp hq,(avg_bounds hf R.pos).2,(avg_bounds hf L.pos).1]

theorem one_atom (P : Law) (f : Z→ℝ) (a : Z) (h : ∀ i, 0<P.p i → i=a) :
    avg f P = f a := by
  have e : ∀ i, P.p i * f i = P.p i * f a := by
    intro i
    by_cases hi : 0<P.p i
    · rw [h _ hi]
    · rw [le_antisymm (not_lt.mp hi) (range_p P i).1,zero_mul,zero_mul]
  unfold avg
  simp_rw [e]
  rw [← Finset.sum_mul,P.sum,one_mul]

theorem two_atoms (P : Law) (f : Z→ℝ) (a c : Z)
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
def crisp (L : Row) := (∀ i, pure (L.pos.p i)) ∧ (∀ i, pure (L.neg.p i))
section Rigidity
variable {u v : Z → ℝ} {L M R : Row} {g w : ℝ}
theorem missing_other (P : Law) (a c : Z)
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
    (hr : 12/7<level u R-level u L) (hl : debt v L<2/21)
    (hm : debt v M<2/21) (hh : debt v R<2/21) :
    ∃ x y : ℝ, price x ∧ price y ∧ level u M-level u L ≤ x+y ∧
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
  have rpm (P : Row) (hp : debt v P<2/21) (i : Z) (hi : 0<P.pos.p i) : i=a ∨ i=c := by
    rcases all i with e|e|e|e
    · exact Or.inl e
    · subst i; exact False.elim (opposed hv hp hh hi hb)
    · exact Or.inr e
    · subst i; exact False.elim (opposed hv hp hl hi hd)
  have rnm (P : Row) (hp : debt v P<2/21) (i : Z) (hi : 0<P.neg.p i) : i=b ∨ i=d := by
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

/-- Under the two gain inequalities forced by an improving opposed collision. -/
theorem terminal_frontier (hg : 1/2<g) (he : g<1) (hu : bounded u) (hv : bounded v)
    (hp : w ≤ 1+(level u R-level u M)/2 - 5*(debt v R+debt v M)/2)
    (hn : w ≤ g*(1+(level u M-level u L)/2) - 3*(debt v L+debt v M)/2) :
    w ≤ wide g ∧ (misses M → w ≤ narrow g) ∧ (crisp M → w ≤ A g) := by
  have ha : A g≤narrow g := le_max_left _ _
  have hs : narrow g≤wide g := le_max_left _ _
  rcases le_or_gt w (A g) with hw|hw
  · exact ⟨hw.trans (ha.trans hs),fun _=>hw.trans ha,fun _=>hw⟩
  have dl := (costs hv L).2.2
  have dm := (costs hv M).2.2
  have dr := (costs hv R).2.2
  have h := slack hg he hw dl dm dr hp hn
  have lr := (costs hu L).1
  have rr := (costs hu R).2.1
  obtain ⟨x,y,hx,hy,ml,rm,hmi,hc⟩ := footprint (L:=L) (M:=M) (R:=R) hu hv
     (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨lo,hi,up⟩ := simple_level (l:=level u L) (m:=level u M) (r:=level u R)
    hg he hw (by linarith) (by linarith) ml rm
  have bd := bounded_gain hx hy lo hi up
  exact ⟨bd.1,fun z => bd.2 (hmi z),fun z => False.elim (pure_impossible (hc z).1 (hc z).2 lo hi)⟩
end Rigidity

/- One physical register. step means zero or one changed coordinates. -/
abbrev Word (D : Type) := D → Bool
def step {D : Type} (x y : Word D) :=
  ∀ i j, x i ≠ y i → x j ≠ y j → i=j

section Cube
variable {D : Type} {x y a b c : Word D}
theorem overlap_code {i : D} (hd : x i ≠ y i)
    (hxa : step x a) (hya : step y a) (hxb : step x b) (hyb : step y b)
    (eq : a i=b i) : a=b := by
  funext j
  by_cases e : i=j
  · rw [←e];exact eq
  by_cases hx : x i=a i
  · have hy : y i≠a i := fun u => hd (hx.trans u.symm)
    have pa : y j=a j := Classical.byContradiction fun h => e (hya i j hy h)
    have pb : y j=b j := Classical.byContradiction fun h => e (hyb i j (by rwa [←eq]) h)
    exact pa.symm.trans pb
  · have pa : x j=a j := Classical.byContradiction fun h => e (hxa i j hx h)
    have pb : x j=b j := Classical.byContradiction fun h => e (hxb i j (by rwa [←eq]) h)
    exact pa.symm.trans pb

theorem three_shared (hxa : step x a) (hya : step y a) (hxb : step x b) (hyb : step y b)
    (hxc : step x c) (hyc : step y c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    x=y := by
  funext i
  by_contra h
  have h1 : a i≠b i := fun eq => hab (overlap_code h hxa hya hxb hyb eq)
  have h2 : a i≠c i := fun eq => hac (overlap_code h hxa hya hxc hyc eq)
  have h3 : b i≠c i := fun eq => hbc (overlap_code h hxb hyb hxc hyc eq)
  cases ha : a i <;> cases hb : b i <;> cases hc : c i <;> simp_all

def bothDirs (J : Fin 3 → Word D) (act : Fin 3→Bool) (r : Fin 3→ℝ) (e : Word D) :=
  (∃ p n, step e (J p) ∧ step e (J n) ∧ act p=true ∧ act n=false ∧ r n < r p) ∧
  (∃ p n, step e (J p) ∧ step e (J n) ∧ act p=true ∧ act n=false ∧ r p < r n)

theorem both_use_all {J : Fin 3→Word D} {act : Fin 3→Bool} {r : Fin 3→ℝ}
    (hx : bothDirs J act r x) (i : Fin 3) : step x (J i) := by
  obtain ⟨⟨p,n,hp,hn,hpt,hnf,elt⟩,⟨q,k,hq,hk,hqt,hkf,mgt⟩⟩ := hx
  by_contra h
  have ip : i ≠ p := by rintro rfl;exact h hp
  have iq : i ≠ q := by rintro rfl;exact h hq
  have in' : i ≠ n := by rintro rfl;exact h hn
  have ik : i ≠ k := by rintro rfl;exact h hk
  have pn : p ≠ n := by rintro rfl;simp_all
  have pk : p ≠ k := by rintro rfl;simp_all
  have qn : q ≠ n := by rintro rfl;simp_all
  have e : p=q := by omega
  have f : n=k := by omega
  rw [e,f] at elt
  exact (not_lt.mpr elt.le) mgt

theorem old_obstruction {J : Fin 3→Word D} {act : Fin 3→Bool} {r : Fin 3→ℝ}
    (unique : Function.Injective J) (hx : bothDirs J act r x) (hy : bothDirs J act r y) :
    x=y :=
  three_shared (both_use_all hx 0) (both_use_all hy 0) (both_use_all hx 1)
    (both_use_all hy 1) (both_use_all hx 2) (both_use_all hy 2)
    (unique.ne (by decide)) (unique.ne (by decide)) (unique.ne (by decide))

theorem aligned {a b r l : ℝ} (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1)
    (hr : r≤1) (hl : -1≤l) (h : 1<(r-l+a-b)/2) : a=1 ∧ b= -1 ∧ l<r := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> refine ⟨?_,?_,?_⟩ <;> linarith

theorem other_aligned {a b r l : ℝ} (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1)
    (hr : -1≤r) (hl : l≤1) (h : 1<(l-r+a-b)/2) : a=1 ∧ b= -1 ∧ r<l :=
  aligned ha hb hl hr h
end Cube

def addr (d x : Nat) : Word (Fin d) := fun i => x.testBit i.val
def edge (d a b : Nat) := step (addr d a) (addr d b)
instance (d a b : Nat) : Decidable (edge d a b) := by unfold edge step; infer_instance
theorem last_hole : ∀ m : Z, ∃ i : Z, ¬ edge 2 m.val i.val := by decide

theorem physical_narrow {M L R : Row} {u v : Z→ℝ} {g w : ℝ} (j : Z)
    (hg : 1/2<g) (he : g<1) (hu : bounded u) (hv : bounded v)
    (hp : w ≤ 1+(level u R-level u M)/2 - 5*(debt v R+debt v M)/2)
    (hn : w ≤ g*(1+(level u M-level u L)/2) - 3*(debt v L+debt v M)/2)
    (h : ∀ i, touches M i → edge 2 j.val i.val) : w ≤ narrow g := by
  obtain ⟨i,hi⟩ := last_hole j
  exact (terminal_frontier hg he hu hv hp hn).2.1 ⟨i,fun hm => hi (h i hm)⟩

/- A layout encodes actual word indices, not independent distances.
   Tuple order in a row: R,L,M. Four final columns are Rp,Rn,Lp,Ln. -/
def rowsOK (d a b c r l m : Nat) :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ r ≠ l ∧ r ≠ m ∧ l ≠ m ∧
  edge d 0 a ∧ edge d 0 b ∧ edge d 0 c ∧
  edge d a r ∧ edge d a m ∧ edge d b r ∧ edge d b m ∧ edge d c l ∧ edge d c m
def finalOK (d r l rp rn lp ln : Nat) :=
  rp ≠ rn ∧ rp ≠ lp ∧ rp ≠ ln ∧ rn ≠ lp ∧ rn ≠ ln ∧ lp ≠ ln ∧
  edge d r rp ∧ edge d r rn ∧ edge d l lp ∧ edge d l ln

instance (d a b c r l m : Nat) : Decidable (rowsOK d a b c r l m) := by unfold rowsOK;infer_instance
instance (d r l rp rn lp ln : Nat) : Decidable (finalOK d r l rp rn lp ln) := by unfold finalOK;infer_instance

theorem three_successors :
    rowsOK 2 0 1 2 1 2 0 ∧ finalOK 2 1 2 0 1 3 2 ∧
    edge 2 0 0 ∧ edge 2 0 1 ∧ edge 2 0 2 := by decide

theorem four_successors :
    rowsOK 3 0 1 2 1 6 0 ∧ finalOK 3 1 6 0 1 4 2 ∧
    edge 3 0 0 ∧ edge 3 0 1 ∧ edge 3 0 4 ∧ edge 3 0 2 := by decide

theorem five_terminal :
    rowsOK 3 0 1 2 1 6 0 ∧ finalOK 3 1 6 0 1 4 6 ∧
    edge 3 0 0 ∧ edge 3 0 2 ∧ (2:Nat)∉[0,1,4,6] := by decide

theorem baseline_A :
    rowsOK 2 0 1 2 1 2 0 ∧ edge 2 0 2 ∧ finalOK 2 1 2 0 1 3 2 ∧
    edge 2 0 0 ∧ edge 2 0 2 := by decide

theorem two_diagonals :
    edge 2 0 1 ∧ edge 2 0 2 ∧ edge 2 1 1 ∧ edge 2 1 0 ∧ edge 2 2 2 ∧ edge 2 2 0 ∧
    finalOK 2 1 2 0 1 3 2 ∧ edge 2 0 0 ∧ edge 2 0 2 := by decide

theorem gains_one :
    edge 2 0 0 ∧ edge 2 0 1 ∧ edge 2 1 0 ∧ edge 2 1 1 ∧ finalOK 2 0 1 0 2 1 3 := by decide

theorem unlimited1 :
    edge 2 0 1 ∧ edge 2 0 0 ∧ edge 2 1 0 ∧ edge 2 1 3 ∧
    edge 2 0 1 ∧ edge 2 0 2 ∧
    (∀ r a y : Fin 2, edge 2 (2*r.val+a.val) (2*r.val+y.val)) := by decide

theorem aliases :
    edge 2 0 0 ∧ edge 2 0 1 ∧
    edge 2 0 2 ∧ edge 2 0 0 ∧ edge 2 0 1 ∧ edge 2 1 3 ∧ edge 2 1 0 ∧ edge 2 1 1 ∧
    finalOK 2 0 1 2 0 1 3 ∧
    edge 2 2 2 ∧ edge 2 2 3 ∧ edge 2 3 2 ∧ edge 2 3 3 := by decide

theorem free_init :
    ∀ h c y : Fin 2, edge 2 (2*h.val+(1-c.val)) (2*h.val+c.val) ∧
    edge 2 (2*h.val+(1-c.val)) (2*(1-h.val)+(1-c.val)) ∧
    (∀ a r : Fin 2, edge 2 (2*r.val+a.val) (2*r.val+y.val)) := by decide

/- Auditing the threshold interval, two-row gain constructions and capacity prices. -/
def FA (x : ℝ) := (x+x^3)/2
def FB (x : ℝ) := x^2
def quart (p s : ℝ) := 3*s^4 - 8*s^3 + 4*s^2 + p^2

theorem first_side (x : ℝ) (hx : 0<x) (hy : x<1) : FB x<FA x := by
  have e : FA x-FB x=x*(1-x)^2/2 := by unfold FA FB; ring
  have h : 0 < x*(1-x)^2 := mul_pos hx (pow_pos (sub_pos.mpr hy) _)
  linarith

theorem interval_law (p s : ℝ) (hs : 0<s) :
    let a := (s-p/s)/2
    let b := (s+p/s)/2
    FB b-FB a=p ∧ FA b-FA a-p=p*quart p s/(8*s^3) := by
  dsimp
  unfold FA FB quart
  constructor <;> field_simp <;> ring

theorem bracketing {z : ℝ} (hz : 0<z) (hz' : z<1) :
    0<quart (z^2) z ∧ quart (z^2) 1<0 := by
  have a : quart (z^2) z=4*z^2*(1-z)^2 := by unfold quart; ring
  have b : quart (z^2) 1=z^4-1 := by unfold quart; ring
  rw [a,b]
  constructor
  · have h : 0 < 1-z := by linarith
    positivity
  · have q : z^2<1 := by nlinarith
    nlinarith [mul_pos (sub_pos.mpr q) (show 0<1+z^2 by positivity)]

theorem endpoints {p s : ℝ} (hp : 0<p) (hs : 0<s) (hu : s<1) (hl : p<s^2) :
    0 < (s-p/s)/2 ∧ (s-p/s)/2 < (s+p/s)/2 ∧ (s+p/s)/2 < 1 := by
  have a : p/s < s := (div_lt_iff₀ hs).mpr (by nlinarith)
  have b := div_pos hp hs
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem receipt_mass {p a b : ℝ} (ha : FA b-FA a=p) (hb : FB b-FB a=p) (s : ℝ) :
    ((FA b+s*FB b)-(FA a+s*FB a))/2 = p*((1+s)/2) := by
  nlinarith [congrArg (fun t=> s*t) hb]

theorem tilted_single (p q : ℝ) :
    ((1:ℝ)+(2*p-1))/2=p ∧
    ((2*p-1)+(2*q-1))/2=p+q-1 := by
  constructor <;> ring

theorem raw_gain (g t : ℝ) :
    (1+(1-t)/2) = (3-t)/2 ∧
    ((1+g)/2*(1+(t+1)/2)+(1-g)/2*(-(1+(t+1)/2)))=g*(3+t)/2 := by
  constructor <;> ring

theorem joined_rates (g : ℝ) :
    (1+g)/2*(3/2)+(1-g)/2*(-1/2)=1/2+g ∧
    (1+g)/2*(3/2)+(1-g)/2*(-3/2)=3*g/2 ∧
    (1+g)/2*2+(1-g)/2*(-2)=2*g ∧
    (1+g)/2*2+(1-g)/2*0=1+g := by
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem two_opposed {g a b w : ℝ} (hg : 0≤g) (h : a+b≤3)
    (hp : w≤g*a) (hn : w≤g*b) : w ≤ 3*g/2 := by
  nlinarith [mul_le_mul_of_nonneg_left h hg]

theorem uncap_first {g : ℝ} : max (A g) (2*g)=max 1 (2*g) := by
  unfold A
  rcases le_total g (1/2) with h|h
  · rw [max_eq_left (by linarith : 1/2+g≤1)]
  rw [max_eq_right (by linarith : 1≤1/2+g),
      max_eq_right (by linarith : 1/2+g≤2*g),max_eq_right (by linarith : 1≤2*g)]

theorem highlight_first :
    risk 1=1/4 ∧ risk (3*(3/4)/2)=39/160 ∧ risk (A (3/4))=19/80 ∧
    risk (2*(3/4))=9/40 ∧ risk (1+3/4)=17/80 ∧ risk 2=1/5 := by
  norm_num [risk,A,max_def]

/- Stronger physical rigidity in the four-corner case with a local reset. -/
theorem reverse_edge {D : Type} {x y : Word D} (h : step x y) : step y x :=
  fun i j hi hj => h i j (Ne.symm hi) (Ne.symm hj)

theorem pinned_middle {D : Type} {z m a b c : Word D}
    (ha : step z a) (hb : step z b) (hc : step z c)
    (h1 : step a m) (h2 : step b m) (h3 : step c m)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) : z=m :=
  three_shared ha (reverse_edge h1) hb (reverse_edge h2) hc (reverse_edge h3) ab ac bc

def spoke (i : Z) : Nat := if i.val=0 then 0 else 2^(i.val-1)

theorem to_spoke : ∀ a : Fin 8, edge 3 0 a.val → ∃ i : Z, a.val=spoke i := by decide
set_option maxHeartbeats 1000000 in
theorem from_pair : ∀ r : Fin 8, ∀ i j : Z, r.val≠0 → i≠j →
    edge 3 r.val (spoke i) → edge 3 r.val (spoke j) →
    r.val=(spoke i ^^^ spoke j) := by decide
set_option maxHeartbeats 1000000 in
theorem all_spokes : ∀ a b c d : Z, a≠b → a≠c → a≠d → b≠c → b≠d → c≠d →
    ((spoke a ^^^ spoke b) ^^^ (spoke c ^^^ spoke d))=7 := by decide

theorem antipodal_extremes {r l a b c d : Fin 8}
    (hr : r.val≠0) (hl : l.val≠0)
    (ha : edge 3 0 a.val) (hb : edge 3 0 b.val) (hc : edge 3 0 c.val) (hd : edge 3 0 d.val)
    (hf : finalOK 3 r.val l.val a.val b.val c.val d.val) :
    (r.val ^^^ l.val)=7 := by
  obtain ⟨i,ea⟩ := to_spoke a ha
  obtain ⟨j,eb⟩ := to_spoke b hb
  obtain ⟨k,ec⟩ := to_spoke c hc
  obtain ⟨m,ed⟩ := to_spoke d hd
  unfold finalOK at hf
  rw [ea,eb,ec,ed] at hf
  obtain ⟨ab,ac,ad,bc,bd,cd,ra,rb,lc,ld⟩ := hf
  have h1 : i≠j := fun e => ab (congrArg spoke e)
  have h2 : k≠m := fun e => cd (congrArg spoke e)
  rw [from_pair r i j hr h1 ra rb,from_pair l k m hl h2 lc ld]
  exact all_spokes i j k m h1 (fun e => ac (congrArg spoke e))
    (fun e => ad (congrArg spoke e)) (fun e => bc (congrArg spoke e))
    (fun e => bd (congrArg spoke e)) h2

end ActiveFlip
end
#print axioms ActiveFlip.competitive
#print axioms ActiveFlip.quiet
#print axioms ActiveFlip.balanced
#print axioms ActiveFlip.level_bound
#print axioms ActiveFlip.level_equality
#print axioms ActiveFlip.exact_free_hits
#print axioms ActiveFlip.exact_local_hits
#print axioms ActiveFlip.window
#print axioms ActiveFlip.peak
#print axioms ActiveFlip.peak_unique
#print axioms ActiveFlip.highlighted
#print axioms ActiveFlip.strong_pair
#print axioms ActiveFlip.slack
#print axioms ActiveFlip.simple_level
#print axioms ActiveFlip.price_sum
#print axioms ActiveFlip.bounded_gain
#print axioms ActiveFlip.pure_impossible
#print axioms ActiveFlip.range_p
#print axioms ActiveFlip.atomic_floor
#print axioms ActiveFlip.some_support
#print axioms ActiveFlip.avg_bounds
#print axioms ActiveFlip.costs
#print axioms ActiveFlip.overlaps
#print axioms ActiveFlip.opposed
#print axioms ActiveFlip.extremes
#print axioms ActiveFlip.one_atom
#print axioms ActiveFlip.two_atoms
#print axioms ActiveFlip.missing_other
#print axioms ActiveFlip.four_cover
#print axioms ActiveFlip.footprint
#print axioms ActiveFlip.terminal_frontier
#print axioms ActiveFlip.overlap_code
#print axioms ActiveFlip.three_shared
#print axioms ActiveFlip.both_use_all
#print axioms ActiveFlip.old_obstruction
#print axioms ActiveFlip.aligned
#print axioms ActiveFlip.other_aligned
#print axioms ActiveFlip.last_hole
#print axioms ActiveFlip.physical_narrow
#print axioms ActiveFlip.three_successors
#print axioms ActiveFlip.four_successors
#print axioms ActiveFlip.five_terminal
#print axioms ActiveFlip.baseline_A
#print axioms ActiveFlip.two_diagonals
#print axioms ActiveFlip.gains_one
#print axioms ActiveFlip.unlimited1
#print axioms ActiveFlip.aliases
#print axioms ActiveFlip.free_init
#print axioms ActiveFlip.first_side
#print axioms ActiveFlip.interval_law
#print axioms ActiveFlip.bracketing
#print axioms ActiveFlip.endpoints
#print axioms ActiveFlip.receipt_mass
#print axioms ActiveFlip.tilted_single
#print axioms ActiveFlip.raw_gain
#print axioms ActiveFlip.joined_rates
#print axioms ActiveFlip.two_opposed
#print axioms ActiveFlip.uncap_first
#print axioms ActiveFlip.highlight_first
#print axioms ActiveFlip.reverse_edge
#print axioms ActiveFlip.pinned_middle
#print axioms ActiveFlip.to_spoke
#print axioms ActiveFlip.from_pair
#print axioms ActiveFlip.all_spokes
#print axioms ActiveFlip.antipodal_extremes
