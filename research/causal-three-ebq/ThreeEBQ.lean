import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace ThreeEBQ
open Real MeasureTheory Set

theorem label_table {X : Type} [Nonempty X] (S : Finset X) {m : ℕ}
    (hm : 0<m) (h : S.card ≤ m) :
    ∃ (e : X → Fin m) (d : Fin m → X), ∀ x ∈ S, d (e x) = x := by
  classical
  let f : ↥S ↪ Fin m :=
    (Fintype.equivFin ↥S).toEmbedding.trans (Fin.castLEEmb (by simpa using h))
  let e (x : X) := if hx : x ∈ S then f ⟨x,hx⟩ else ⟨0,hm⟩
  let d := Function.extend f (fun s : ↥S => (s:X)) (fun _ => Classical.ofNonempty)
  refine ⟨e,d,?_⟩
  intro x hx
  unfold e d
  rw [dite_eq_left hx]
  exact f.injective.extend_apply _ _ ⟨x,hx⟩

section Core

variable {H B A T W : Type} [Fintype T] [Fintype H] [DecidableEq W]


def vocabulary3 (D : Finset (A × (T → W))) :=
  D.biUnion fun j => Finset.univ.image j.2

def canSeal (ok : H → B → (A × (T → W)) → Prop)
    (M K L : ℕ) :=
  ∃ (e : H → Fin M) (f : Fin M → B → Fin K)
    (a : Fin K → A) (w : Fin K → T → Fin L) (d : Fin L → W),
    ∀ h b,ok h b (a (f (e h) b),d ∘ w (f (e h) b))

def aligned (ok : H → B → (A × (T → W)) → Prop)
    (M K L : ℕ) :=
  ∃ (D : Finset (A × (T → W))) (C : Finset (Finset H)),
     D.card ≤ K ∧ (vocabulary3 D).card ≤ L ∧ C.card ≤ M ∧
     (∀ h, ∃ G ∈ C,h ∈ G) ∧
     ∀ G ∈ C,∀ b,∃ j ∈ D,∀ h ∈ G,ok h b j

theorem nested_cut_iff [Nonempty A] [Nonempty W]
    (ok : H → B → (A × (T → W)) → Prop) {M K L : ℕ}
    (hm : 0<M) (hk : 0<K) (hl : 0<L) :
    canSeal ok M K L ↔ aligned ok M K L := by
  classical
  constructor
  · rintro ⟨e,f,a,w,d,hp⟩
    let row := fun j => (a j,d ∘ w j)
    let block := fun z => Finset.univ.filter fun h => e h=z
    refine ⟨Finset.univ.image row,Finset.univ.image block,
      Finset.card_image_le.trans (by simp),?_,Finset.card_image_le.trans (by simp),?_,?_⟩
    · have hs : vocabulary3 (Finset.univ.image row) ⊆ Finset.univ.image d := by
        intro x hx
        obtain ⟨t,ht,hx'⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hx'
        exact Finset.mem_image.mpr ⟨w j r,Finset.mem_univ _,rfl⟩
      exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (by simp))
    · intro h
      exact ⟨block (e h),Finset.mem_image_of_mem _ (Finset.mem_univ _),by simp [block]⟩
    · intro G hG b
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hG
      refine ⟨row (f z b),Finset.mem_image_of_mem _ (Finset.mem_univ _),?_⟩
      intro h hh
      have he := (Finset.mem_filter.mp hh).2
      change e h=z at he
      subst z
      exact hp h b
  · rintro ⟨D,C,hk',hl',hm',hall,hrow⟩
    obtain ⟨le1,ld1,h1⟩ := label_table C hm hm'
    obtain ⟨le2,ld2,h2⟩ := label_table D hk hk'
    obtain ⟨le3,ld3,h3⟩ := label_table (vocabulary3 D) hl hl'
    choose S hs hG using hall
    have aux (G : Finset H) (b : B) :
        ∃ j : A × (T → W), G ∈ C → j ∈ D ∧ ∀ h ∈ G,ok h b j := by
      by_cases hg : G∈C
      · obtain ⟨j,hj,hp⟩ := hrow G hg b
        exact ⟨j,fun _ => ⟨hj,hp⟩⟩
      · exact ⟨Classical.ofNonempty,fun h => (hg h).elim⟩
    choose J hJ using aux
    refine ⟨fun h => le1 (S h),fun z b => le2 (J (ld1 z) b),fun i => (ld2 i).1,
      fun i t => le3 ((ld2 i).2 t),ld3,?_⟩
    intro h b
    obtain ⟨hj,hp⟩ := hJ _ b (hs h)
    dsimp
    rw [h1 _ (hs h),h2 _ hj]
    have he : ld3 ∘ (fun t => le3 ((J (S h) b).2 t)) = (J (S h) b).2 := by
      funext t
      exact h3 _ (Finset.mem_biUnion.mpr ⟨_,hj,Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩)
    rw [he]
    exact hp _ (hG h)

end Core


def sgn (b : Bool) : ℝ := if b then 1 else -1

def drive (s t : ℝ) : ℝ := (3*s-t)/4

theorem probe_coeff (s t : ℝ) :
    (3 * drive s t + drive t s)/4 = s/2 := by
  unfold drive
  ring

theorem strictly_positive {s t y : ℝ} (hs : 0≤s) (hs' : s≤1)
    (ht : 0≤t) (ht' : t≤1) (hy : y=1 ∨ y= -1) :
    1/8 ≤ (1 + drive s t * y)/2 ∧ (1 + drive s t * y)/2 ≤ 7/8 := by
  unfold drive
  rcases hy with h|h <;> rw [h] <;> constructor <;> linarith

def s4 (f : Bool → Bool → ℝ) : ℝ :=
  f false false + f false true + f true false + f true true

def truth (q x y : Bool) := sgn x + sgn q * sgn y

def tilt (r : ℝ) (yArm t x y : Bool) :=
  1 + sgn t * r * (if yArm then sgn y else sgn x)

theorem posterior (r : ℝ) (i t q : Bool) :
    s4 (tilt r i t) = 4 ∧
    s4 (fun x y => tilt r i t x y * truth q x y) = 4*r*sgn t*(if i then sgn q else 1) ∧
    s4 (fun x y => tilt r i t x y * truth q x y ^ 2) = 8 := by
  cases i <;> cases t <;> cases q <;> simp [s4,tilt,truth,sgn] <;> ring_nf <;> simp

theorem cell_formula (t q : Bool) (a b u v : ℝ) :
    2-(a+sgn q*b)*sgn t*((u+sgn q*v)/2)+((u+sgn q*v)/2)^2-7/4 =
     (1+(u+sgn q*v)^2-2*(a+sgn q*b)*sgn t*(u+sgn q*v))/4 := by ring

theorem axes (a b u v t : ℝ) :
    ((1+(u+v)^2-2*(a+b)*t*(u+v))/4 + (1+(u-v)^2-2*(a-b)*t*(u-v))/4)/2 =
      (1+u^2+v^2-2*t*(a*u+b*v))/4 := by ring

theorem letters (t q : Bool) (active yArm : Bool) (v : ℝ) :
    let slope := if active then (sgn t * (if yArm then sgn q else 1))/2 else 0
    2 - 2*slope*v + v^2 - 7/4 =
      (v-slope)^2 + if active then 0 else 1/4 := by
  cases t <;> cases q <;> cases active <;> cases yArm <;> norm_num [sgn] <;> ring

abbrev Arm := Fin 5
abbrev Hist := Fin 3

def valid (h : Hist) (b : Bool) (i : Arm) : Bool :=
  match h.val,b with
  | 0,false => i==0
  | 0,true => i==1 || i==4
  | 1,false => i != 0
  | 1,true => i==0 || i==1 || i==3
  | _,false => i==0 || i==2 || i==3
  | _,true => i==0 || i==2 || i==4

def side (i : Arm) : Bool := i==3 || i==4
def alt (i : Arm) : Bool := i==1 || i==2

theorem balance : ∀ h b,
    ((valid h b 1).toNat + (valid h b 2).toNat) =
    ((valid h b 3).toNat + (valid h b 4).toNat) := by decide

theorem incomparable : ∀ i j : Arm, i≠j → ∃ h b,valid h b i=true ∧ valid h b j=false := by
  decide

theorem width4 : ∀ i : Arm,
    (valid 0 false i).toNat + (valid 0 true i).toNat +
    (valid 1 false i).toNat + (valid 1 true i).toNat +
    (valid 2 false i).toNat + (valid 2 true i).toNat ≤ 4 := by decide

theorem distinct_letters : ∀ i j t u : Bool,
    (∀ q : Bool, (if i then t==q else t) = (if j then u==q else u)) →
    i=j ∧ t=u := by decide

theorem monochrome_row : ∀ a b : Arm,
    valid 0 false a=true → valid 0 true b=true → side a=side b →
      a=0 ∧ b=1 := by decide


abbrev E := Hist → Bool
abbrev F := Bool → Bool → Bool
abbrev C := Bool → Arm
def J (e : E) (f : F) (h : Hist) (b : Bool) := f (e h) b
def success (e : E) (f : F) (c : C) (h : Hist) (b : Bool) : Prop :=
  valid h b (c (J e f h b)) = true
def pass (e : E) (f : F) (c : C) (h : Hist) := ∀ b,success e f c h b
def mono (c : C) := ∀ x y,side (c x)=side (c y)
def misses (e : E) (f : F) (c : C) (i : Hist) :=
  mono c ∧ ¬pass e f c i ∧ ∀ h,h ≠ i → pass e f c h
def eventF (e : E) (f : F) := J e f 0 false = J e f 1 false
def eventC (c : C) := ∀ j,valid 0 true (c j)=false

theorem two_points (a b x : Bool) (h : a≠b) : x=a ∨ x=b := by
  cases a <;> cases b <;> cases x <;> simp_all

theorem slots {a b : Bool} {c : C} (h : c a ≠ c b) (x : Bool) :
    x=a ∨ x=b := two_points _ _ _ (fun e => h (congrArg c e))

theorem separation01 {e : E} {f : F} {c : C}
    (h0 : pass e f c 0) (h1 : pass e f c 1) : e 0 ≠ e 1 := by
  intro he
  have h := h0 false
  unfold success J at h
  rw [he] at h
  exact (show ∀ a,valid 0 false a=true → valid 1 false a=true → False from by decide)
    _ h (h1 false)

theorem row0 {e : E} {f : F} {c : C}
    (hc : mono c) (h0 : pass e f c 0) :
    c (J e f 0 false) = 0 ∧ c (J e f 0 true) = 1 :=
  monochrome_row _ _ (h0 false) (h0 true) (hc _ _)

theorem separation02 {e : E} {f : F} {c : C}
    (hc : mono c) (h0 : pass e f c 0) (h2 : pass e f c 2) : e 0 ≠ e 2 := by
  intro he
  have h := (row0 hc h0).2
  unfold J at h
  rw [he] at h
  have hh := h2 true
  unfold success J at hh
  rw [h] at hh
  exact (by decide : valid 2 true 1 ≠ true) hh

theorem forcedAC {e : E} {f : F} {c : C}
    (hc : mono c) (he : e 1=e 2) (h1 : pass e f c 1) (h2 : pass e f c 2) :
    eventC c := by
  have hp : ∀ a b,valid 1 false a=true → valid 2 false a=true →
      valid 1 true b=true → valid 2 true b=true → side a=side b →
      a≠b ∧ valid 0 true a=false ∧ valid 0 true b=false := by decide
  have hh (b : Bool) : valid 1 b (c (J e f 2 b))=true := by
    have h := h1 b
    unfold success J at h
    rw [he] at h
    exact h
  obtain ⟨hn,hs,ht⟩ := hp _ _ (hh false) (h2 false) (hh true) (h2 true) (hc _ _)
  intro j
  rcases slots hn j with rfl|rfl
  · exact hs
  · exact ht

theorem no_paste {e : E} {f : F} {c : C}
    (hc : mono c) (hp : ∀ h,pass e f c h) : False := by
  have h01 := separation01 (hp 0) (hp 1)
  have h02 := separation02 hc (hp 0) (hp 2)
  have h12 := (two_points _ _ (e 1) h02).resolve_left (Ne.symm h01)
  have he := forcedAC hc h12 (hp 1) (hp 2) (J e f 0 true)
  exact (by decide : false≠true) (he.symm.trans (hp 0 true))

theorem miss1_forcesF {e : E} {f : F} {c : C} (h : misses e f c 1) : eventF e f := by
  obtain ⟨ha,hb⟩ := row0 h.1 (h.2.2 0 (by decide))
  have hn : c (J e f 0 false) ≠ c (J e f 0 true) := by
    rw [ha,hb];decide
  by_contra hf
  apply h.2.1
  intro b
  cases b
  · have hj := (slots hn (J e f 1 false)).resolve_left (Ne.symm hf)
    unfold success
    rw [hj,hb]
    decide
  · unfold success
    rcases slots hn (J e f 1 true) with h|h
    · rw [h,ha];decide
    · rw [h,hb];decide

theorem miss0_forcesC {e : E} {f : F} {c : C} (he : e 1=e 2)
    (h : misses e f c 0) : eventC c :=
  forcedAC h.1 he (h.2.2 1 (by decide)) (h.2.2 2 (by decide))

theorem shared_group {e : E} {f f' : F} {c c' : C}
    (h1 : misses e f c 1) (h2 : misses e f' c' 2) : e 1=e 2 := by
  have ha := separation01 (h2.2.2 0 (by decide)) (h2.2.2 1 (by decide))
  have hb := separation02 h1.1 (h1.2.2 0 (by decide)) (h1.2.2 2 (by decide))
  exact (two_points _ _ _ hb).resolve_left (Ne.symm ha)

theorem bad_cross {e : E} {f : F} {c : C} (hf : eventF e f) (hc : eventC c) :
    ¬ (∃ k t,∀ i : Hist,∀ b, i=k ∧ b=t ∨ success e f c i b) := by
  rintro ⟨k,t,h⟩
  obtain ⟨rfl,rfl⟩ := (h 0 true).resolve_right (fun h => (by decide : false≠true)
    ((hc (J e f 0 true)).symm.trans h))
  have h0 := (h 0 false).resolve_left (by decide)
  have h1 := (h 1 false).resolve_left (by decide)
  unfold eventF at hf
  unfold success at h0 h1
  rw [hf] at h0
  exact (show ∀ a,valid 0 false a=true → valid 1 false a=true → False from by decide) _ h0 h1


def bill (n x y u v w z : ℝ) :=
 (12 + n*(u^2+v^2) + (12-n)*(w^2+z^2) - 2*(x*(u-w)+y*(v-z)))/48

theorem complete (n x y u v w z : ℝ) :
    n*(12-n)*(48*bill n x y u v w z-12) + 12*(x^2+y^2) =
      (12-n)*((n*u-x)^2+(n*v-y)^2) +
      n*(((12-n)*w+x)^2+((12-n)*z+y)^2) := by
  unfold bill
  ring

theorem small_signal {n x y u v w z : ℝ}
    (h : 0≤n) (h' : n≤12) (hxy : 9*(x^2+y^2) ≤ 5*n*(12-n)) :
    1/9 ≤ bill n x y u v w z := by
  rcases eq_or_lt_of_le h with he|hn
  · subst n
    have hx : x=0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg y,sq_nonneg x])
    have hy : y=0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg x,sq_nonneg y])
    rw [hx,hy]; unfold bill;nlinarith [sq_nonneg v,sq_nonneg w,sq_nonneg z]
  rcases eq_or_lt_of_le h' with he|hn'
  · subst n
    have hx : x=0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg y,sq_nonneg x])
    have hy : y=0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg x,sq_nonneg y])
    rw [hx,hy]; unfold bill;nlinarith [sq_nonneg v,sq_nonneg u]
  have hs : 0 ≤ n*(12-n)*(48*bill n x y u v w z-12) + 12*(x^2+y^2) := by
    rw [complete]
    have : 0 < 12-n := by linarith
    positivity
  apply le_of_mul_le_mul_left _ (mul_pos hn (sub_pos.mpr hn'))
  linarith only [hxy,hs]

theorem one_split {s n x y : ℝ} (hs : 0≤s) (hs' : s≤6)
    (hn : n=s ∨ n=12-s) (h₁ : x^2+y^2≤s^2) (h₂ : x^2+y^2≤16) :
    9*(x^2+y^2) ≤ 5*n*(12-n) := by
  have hi : n*(12-n) = s*(12-s) := by rcases hn with h|h <;> rw [h]; ring
  rw [mul_assoc 5 n,hi]
  rcases le_total s 4 with h|h
  · nlinarith only [h₁, mul_nonneg hs (show 0≤60-14*s by linarith)]
  · nlinarith only [h₂, mul_nonneg (sub_nonneg.mpr h) (show 0≤8-s by linarith)]

theorem both_split {x y : ℝ}
    (hx : |x|≤4) (hy : |y|≤4) (ht : |x|+|y|≤6) :
    9*(x^2+y^2) ≤ 5*(6:ℝ)*(12-6) := by
  have h : |x|^2+|y|^2 ≤ 20 := by
    rcases le_total |x| 2 with h|h
    · nlinarith only [sq_le_sq₀ (abs_nonneg x) (show (0:ℝ) ≤ 2 by norm_num) |>.mpr h,
                       sq_le_sq₀ (abs_nonneg y) (show (0:ℝ) ≤ 4 by norm_num) |>.mpr hy]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx),
        mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 6-|x|+|y| by linarith [abs_nonneg y])]
  rw [sq_abs,sq_abs] at h
  linarith only [h]

def phi (p : ℝ) := p/4-p^2/16

theorem five_valid {p x y u v w z : ℝ} (h : x^2+y^2 ≤ (6-3*p)^2) :
    phi p ≤ bill 6 x y u v w z := by
  have h' := complete 6 x y u v w z
  unfold phi
  linarith only [h,h',sq_nonneg (6*u-x),sq_nonneg (6*v-y),
    sq_nonneg ((12-6)*w+x),sq_nonneg ((12-6)*z+y)]

theorem shrinkage (p x : ℝ) :
     (1/4+x^2-(1-p/2)*x) = phi p + (x-(1-p/2)/2)^2 := by
  unfold phi;ring

theorem public_floor : phi (1/3)=11/144 := by norm_num [phi]

theorem matched_payoff :
    (2 * (1/4+(5/12:ℝ)^2-5/12) + (1/4+(5/12:ℝ)^2-(1/2)*(5/12)))/3 =
    11/144 := by norm_num

theorem two_labels {u v u' v' : ℝ}
    (hd : 1 ≤ (u-u')^2+(v-v')^2) (x y : ℝ) :
    1/2 ≤ ((x-u)^2+(y-v)^2)+((x-u')^2+(y-v')^2) := by
  nlinarith only [hd,sq_nonneg (2*x-u-u'),sq_nonneg (2*y-v-v')]


abbrev Site := Hist × Bool
abbrev W := Bool → Bool → Bool

def usable (i : Arm) : Finset Site :=
  Finset.univ.filter fun k => valid k.1 k.2 i = true

def track (e : E) (f : F) (c : C) (w : W) (d : Bool) : Finset Site :=
  Finset.univ.filter fun k =>
    let j := J e f k.1 k.2
    valid k.1 k.2 (c j) = true ∧ side (c j)=d ∧ w j false ≠ w j true

theorem sites : Fintype.card Site = 6 := by simp [Site,Hist]

theorem support4 : ∀ i : Arm,(usable i).card ≤ 4 := by
  decide

theorem track_hit {e : E} {f : F} {c : C} {w : W} {d : Bool} {k : Site}
    (hk : k∈track e f c w d) :
    success e f c k.1 k.2 ∧ side (c (J e f k.1 k.2))=d ∧
       w (J e f k.1 k.2) false ≠ w (J e f k.1 k.2) true :=
  (Finset.mem_filter.mp hk).2

theorem high_uses_both {e : E} {f : F} {c : C} {w : W} {d : Bool}
    (hn : 5 ≤ (track e f c w d).card) (j : Bool) :
    ∃ k ∈ track e f c w d,J e f k.1 k.2=j := by
  by_contra h
  have hi : track e f c w d ⊆ usable (c (!j)) := by
    intro k hk
    have hx : J e f k.1 k.2 ≠ j := fun he => h ⟨k,hk,he⟩
    have he := (two_points j (!j) (J e f k.1 k.2) (by cases j <;> decide)).resolve_left hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [←he]
    exact (track_hit hk).1
  have hf := (Finset.card_le_card hi).trans (support4 _)
  omega

theorem high_mono {e : E} {f : F} {c : C} {w : W} {d : Bool}
    (hn : 5 ≤ (track e f c w d).card) :
    mono c ∧ ∀ j, side (c j)=d ∧ w j false ≠ w j true := by
  have h (j : Bool) : side (c j)=d ∧ w j false ≠ w j true := by
    obtain ⟨k,hk,he⟩ := high_uses_both hn j
    rw [←he]
    exact (track_hit hk).2
  exact ⟨fun i j => (h i).1.trans (h j).1.symm,h⟩

def golden (e : E) (f : F) (c : C) (w : W) (i : Hist) :=
  misses e f c i ∧ (∀ j,w j false ≠ w j true) ∧
    ∃ t,∀ h b,h=i ∧ b=t ∨ success e f c h b

theorem high_exact {e : E} {f : F} {c : C} {w : W} {d : Bool}
    (hn : 5 ≤ (track e f c w d).card) : ∃ i,golden e f c w i := by
  obtain ⟨hm,hs⟩ := high_mono hn
  have hbad : ∃ i t,¬success e f c i t := by
    by_contra! h
    exact no_paste hm h
  obtain ⟨i,t,hb⟩ := hbad
  have hmem : (i,t)∉track e f c w d := fun h => hb (track_hit h).1
  have hs' : track e f c w d = Finset.univ.erase (i,t) := by
    refine Finset.eq_of_subset_of_card_le (fun k hk =>
      Finset.mem_erase.mpr ⟨fun h => hmem (h ▸ hk),Finset.mem_univ _⟩) ?_
    simpa [Finset.card_erase_of_mem,sites] using hn
  have hx (h : Hist) (b : Bool) (hab : (h,b) ≠ (i,t)) : success e f c h b := by
    have hmem' : (h,b) ∈ track e f c w d := by
      rw [hs']
      exact Finset.mem_erase.mpr ⟨hab,Finset.mem_univ _⟩
    exact (track_hit hmem').1
  refine ⟨i,⟨hm,fun h => hb (h t),fun h he b => hx h b
    (fun h' => he (congrArg Prod.fst h'))⟩,fun j => (hs j).2,t,?_⟩
  intro h b
  by_cases he : (h,b)=(i,t)
  · exact Or.inl (Prod.mk.inj he)
  · exact Or.inr (hx h b he)

theorem bounded_or_gold (e : E) (f : F) (c : C) (w : W) :
    (∀ d,(track e f c w d).card ≤ 4) ∨ ∃ i, golden e f c w i := by
  by_cases hv : ∀ d,(track e f c w d).card ≤ 4
  · exact Or.inl hv
  · push Not at hv
    obtain ⟨d,hd⟩ := hv
    exact Or.inr (high_exact hd)

theorem gold_exclusion {e : E} {f : F} {c : C} {w : W} {i : Hist}
    (h₁ : eventF e f) (h₂ : eventC c) : ¬ golden e f c w i := by
  rintro ⟨_,_,t,ht⟩
  exact bad_cross h₁ h₂ ⟨i,t,ht⟩


section Local

variable {Ω : Type} [Fintype Ω]

def mass (p : Ω → ℝ) (E : Ω → Prop) : ℝ := by
  classical
  exact ∑ ω, if E ω then p ω else 0

theorem monotone_event {p : Ω → ℝ} {G D : Ω → Prop}
    (hp : ∀ i,0≤p i) (h : ∀ i,G i → D i) :
    mass p G ≤ mass p D := by
  unfold mass
  apply Finset.sum_le_sum
  intro i _
  by_cases hg : G i
  · simp only [ite_eq_left hg,ite_eq_left (h i hg),le_refl]
  · rw [ite_eq_right hg]
    split <;> simp [hp]

theorem positive_event {p : Ω → ℝ} {G : Ω → Prop}
    (h : 1/4 < mass p G) : ∃ ω,G ω := by
  by_contra! hn
  simp [mass,hn] at h
  norm_num at h

def avg3 (r : Hist → ℝ) : ℝ := (r 0 + r 1 + r 2)/3
def tilted (r : Hist → ℝ) (i : Hist) := 17/16 * avg3 r - r i/16

theorem base_bound {p : Ω → ℝ} {r : Ω → Hist → ℝ} {R : ℝ}
    (h : ∀ j,∑ ω,p ω*r ω j ≤ R) :
    ∑ ω,p ω*avg3 (r ω) ≤ R := by
  have he : ∑ ω,p ω*avg3 (r ω) = ((∑ ω,p ω*r ω 0)+(∑ ω,p ω*r ω 1)+
      (∑ ω,p ω*r ω 2))/3 := by
    simp [avg3,mul_div_assoc',mul_add,← Finset.sum_div,Finset.sum_add_distrib]
  rw [he];linarith only [h 0,h 1,h 2]

theorem tilted_bound {p : Ω → ℝ} {r : Ω → Hist → ℝ} {R : ℝ}
    (h : ∀ j,∑ ω,p ω*r ω j ≤ R) (i : Hist) :
    ∑ ω,p ω*tilted (r ω) i ≤ R := by
  let v j := ∑ ω,p ω*r ω j
  have he : ∑ ω,p ω*tilted (r ω) i = tilted v i := by
    unfold tilted avg3
    dsimp [v]
    rw [←Finset.sum_add_distrib, ←Finset.sum_add_distrib,
      Finset.sum_div,Finset.mul_sum,Finset.sum_div,←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun w _ => by ring)
  rw [he]
  have h' : ∀ j,v j ≤ R := h
  have hs : i=0 ∨ i=1 ∨ i=2 := (by decide : ∀ j : Hist,j=0 ∨ j=1 ∨ j=2) i
  rcases hs with rfl|rfl|rfl <;> unfold tilted avg3 <;> linarith only [h' 0,h' 1,h' 2]

theorem event_bill {p r : Ω → ℝ} {D : Ω → Prop} {a b R : ℝ}
    (hp : ∀ i,0≤p i) (hu : ∑ i,p i = 1)
    (hs : ∀ i,D i → a ≤ r i) (ht : ∀ i,¬ D i → b ≤ r i)
    (hr : ∑ i, p i * r i ≤ R) :
    b+(a-b)*mass p D ≤ R := by
  have he : b+(a-b)*mass p D =
      b * (∑ i,p i) + (a-b)*mass p D := by rw [hu,mul_one]
  rw [he]
  unfold mass
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine le_trans (Finset.sum_le_sum ?_) hr
  intro i _
  split
  · rename_i h
    linarith only [mul_le_mul_of_nonneg_left (hs i h) (hp i)]
  · rename_i h
    linarith only [mul_le_mul_of_nonneg_left (ht i h) (hp i)]

def deterministic_bills (r : Hist → ℝ) (tag : Option Hist) : Prop :=
  (tag = none → 1/9 ≤ avg3 r) ∧
  (tag ≠ none → 11/144 ≤ avg3 r) ∧
  (∀ i,tag=some i → phi (7/24) ≤ tilted r i) ∧
  (∀ i,tag≠some i → phi (17/48) ≤ tilted r i)

theorem large_classes {p : Ω → ℝ} {r : Ω → Hist → ℝ}
    {tag : Ω → Option Hist} {R : ℝ}
    (hp : ∀ i,0≤p i) (hu : ∑ i,p i = 1)
    (hs : ∀ i,deterministic_bills (r i) (tag i))
    (hr : ∀ j,∑ ω,p ω*r ω j ≤ R)
    (hv : R≤11/144+1/1024) :
    mass p (fun i => tag i=none) ≤ 9/320 ∧
    ∀ j,1/4 < mass p (fun i => tag i=some j) := by
  constructor
  · have h₀ := event_bill (D:=fun i => tag i=none) hp hu
      (fun i => (hs i).1) (fun i => (hs i).2.1) (base_bound hr)
    linarith only [hv,h₀]
  · intro j
    have h₁ := event_bill (D:=fun i => tag i=some j) hp hu
      (fun i => (hs i).2.2.1 j) (fun i => (hs i).2.2.2 j) (tilted_bound hr j)
    unfold phi at h₁
    linarith only [hv,h₁]

theorem local_separation {p : Ω → ℝ} {r : Ω → Hist → ℝ}
    {tag : Ω → Option Hist} {R : ℝ}
    (e : E) (f : Ω → F) (c : Ω → C) (w : Ω → W)
    (hp : ∀ i,0≤p i) (hu : ∑ i,p i = 1)
    (hfit : ∀ i j,tag i=some j → golden e (f i) (c i) (w i) j)
    (hind : mass p (fun i => eventF e (f i) ∧ eventC (c i)) =
      mass p (fun i => eventF e (f i)) * mass p (fun i => eventC (c i)))
    (hs : ∀ i,deterministic_bills (r i) (tag i))
    (hr : ∀ j,∑ ω,p ω*r ω j ≤ R) :
    11/144+1/1024 < R := by
  by_contra! hv
  obtain ⟨hb,hg⟩ := large_classes hp hu hs hr hv
  obtain ⟨j,hj⟩ := positive_event (hg 1)
  obtain ⟨k,hk⟩ := positive_event (hg 2)
  have he := shared_group (hfit j _ hj).1 (hfit k _ hk).1
  have hF : 1/4 < mass p (fun i => eventF e (f i)) :=
    lt_of_lt_of_le (hg 1) (monotone_event hp (fun i h => miss1_forcesF (hfit i _ h).1))
  have hC : 1/4 < mass p (fun i => eventC (c i)) :=
    lt_of_lt_of_le (hg 0) (monotone_event hp (fun i h => miss0_forcesC he (hfit i _ h).1))
  have hcross : mass p (fun i => eventF e (f i) ∧ eventC (c i)) ≤ 9/320 := by
    apply le_trans _ hb
    apply monotone_event hp
    intro i h
    cases ht : tag i
    · rfl
    · rename_i j'
      exact (gold_exclusion h.1 h.2 (hfit i j' ht)).elim
  rw [hind] at hcross
  linarith only [hcross,mul_lt_mul_of_pos_right hF (show 0< mass p (fun i => eventC (c i)) by
    linarith only [hC]),hC]

end Local


def wire {U V D : Type} (tag : Arm → Bool) (e : Hist → U)
    (f : U → Bool → V) (a : V → Arm) (w : V → Bool → D)
    (d : D → Bool × Bool) : Prop :=
  ∀ h b,valid h b (a (f (e h) b))=true ∧
    ∀ t,d (w (f (e h) b) t)=(tag (a (f (e h) b)),t)

def flipRows (z b : Bool) := xor z b
def ab (z : Bool) : Arm := if z then 1 else 0
def ae (z : Bool) : Arm := if z then 4 else 0
def finish (_ : Bool) (t : Bool) := t
def readX (t : Bool) := (false,t)

theorem pass322 :
    wire side id (fun (h : Hist) b =>
      if h=0 then b else if h=1 then !b else false) ab finish readX := by
  unfold wire
  decide

theorem pass232 :
    wire side (fun h => h != 0)
      (fun z b => if z then (if b then (0:Hist) else 2) else (if b then 1 else 0))
      (fun i => ⟨i.val,by omega⟩) (fun _ t => t) readX := by
  unfold wire
  decide

theorem pass224 :
    wire side (fun h => h==1) flipRows ae (fun z t => (z,t)) id := by
  unfold wire
  decide

theorem easy222 :
    wire alt (fun h => h==1) flipRows ae finish readX := by
  unfold wire
  decide

theorem incompatible {D : Type} [Fintype D] {e : E} {f : F} {a : C}
    {w : Bool → Bool → D} {d : D → Bool × Bool}
    (hp : wire side e f a w d) : 4≤Fintype.card D := by
  have hv (h : Hist) : pass e f a h := fun b => (hp h b).1
  have hn : ¬ mono a := fun hc => no_paste hc hv
  have hs : Function.Injective (side ∘ a) := by
    intro x y he
    by_contra hxy
    apply hn
    intro u v
    change side (a x)=side (a y) at he
    rcases two_points _ _ u hxy with rfl|rfl <;>
      rcases two_points _ _ v hxy with rfl|rfl <;> first | rfl | exact he | exact he.symm
  have hj : J e f 0 false ≠ J e f 0 true := by
    intro hj
    have h := hv 0 false
    unfold success at h
    rw [hj] at h
    exact (by decide : ∀ j,valid 0 false j=true → valid 0 true j=true → False) _ h (hv 0 true)
  have hall (j t : Bool) : d (w j t)=(side (a j),t) := by
    rcases two_points _ _ j hj with rfl|rfl
    · exact (hp 0 false).2 t
    · exact (hp 0 true).2 t
  have hin : Function.Injective (fun p : Bool × Bool => w p.1 p.2) := by
    rintro ⟨v,x⟩ ⟨u,y⟩ he
    change w v x=w u y at he
    have hq := congrArg d he
    rw [hall,hall] at hq
    exact Prod.ext (hs (Prod.mk.inj hq).1) (Prod.mk.inj hq).2
  simpa using Fintype.card_le_of_injective _ hin

def leftEnc (k : Hist) : E := fun i => if k=1 then i==2 else i==1
def rightEnc : E := fun i => i != 0
def middle (k : Hist) : F := fun z b =>
  if k=0 then z && !b else if k=1 then (!z && b) else flipRows z b
def rightArm (k : Hist) : C := fun j => if j && k==0 then 2 else ab j

def pattern (e : E) (f : F) (c : C) (k : Hist) : Prop :=
   ∀ i,
    let outcome := fun b => c (f (e i) b)
    ∀ b,side (outcome b)=false ∧
    (valid i false (outcome false)).toNat + (valid i true (outcome true)).toNat =
      (if i=k then 1 else 2)

theorem first_seam : ∀ k,pattern (leftEnc k) (middle k) ab k := by
  unfold pattern
  decide

theorem second_seam : ∀ k,pattern rightEnc (middle k) (rightArm k) k := by
  unfold pattern
  decide


def ordinary (v : ℝ) :=
  ∃ n x y u a w z : ℝ,
    (0≤n ∧ n≤12) ∧ v=bill n x y u a w z ∧
      ((x=0 ∧ y=0) ∨ (n=6 ∧ |x|≤4 ∧ |y|≤4 ∧ |x|+|y|≤6) ∨
       (∃ s : ℝ,0≤s ∧ s≤6 ∧ (n=s ∨ n=12-s) ∧ x^2+y^2≤s^2 ∧ x^2+y^2≤16))

def stamped (v p : ℝ) :=
  ∃ x y u a w z : ℝ, v=bill 6 x y u a w z ∧ x^2+y^2 ≤ (6-3*p)^2

theorem ordinary_cost {v : ℝ} (hv : ordinary v) : 1/9 ≤ v := by
  obtain ⟨n,x,y,u,a,w,z,⟨hn,hn'⟩,rfl,h⟩ := hv
  apply small_signal hn hn'
  rcases h with ⟨rfl,rfl⟩|⟨rfl,hx,hy,ht⟩|⟨_,hs,hs',hk,h₁,h₂⟩
  · nlinarith only [mul_nonneg hn (sub_nonneg.mpr hn')]
  · exact both_split hx hy ht
  · exact one_split hs hs' hk h₁ h₂

theorem stamped_cost {v p : ℝ} (h : stamped v p) : phi p ≤ v := by
  obtain ⟨x,y,u,a,w,z,rfl,h⟩ := h
  exact five_valid h

theorem ordinary_schedule {r : Hist → ℝ} (hn : ∀ i,0≤r i) (hv : ordinary (avg3 r)) :
    deterministic_bills r none := by
  have hm := ordinary_cost hv
  refine ⟨fun _ => hm,fun h => (h rfl).elim,fun i h => (by cases h),fun i _ => ?_⟩
  unfold tilted phi
  have haux : r i ≤ 3*avg3 r := by
    have hs : i=0 ∨ i=1 ∨ i=2 := (by decide : ∀ j : Hist,j=0 ∨ j=1 ∨ j=2) i
    rcases hs with rfl|rfl|rfl <;> unfold avg3 <;> linarith only [hn 0,hn 1,hn 2]
  linarith only [hm,haux]

theorem stamped_schedule {r : Hist → ℝ} {j : Hist}
    (hb : stamped (avg3 r) (1/3))
    (ht : ∀ i, stamped (tilted r i) (if i=j then 7/24 else 17/48)) :
    deterministic_bills r (some j) := by
  refine ⟨fun h => (by cases h), fun _ => ?_, ?_, ?_⟩
  · rw [← public_floor];exact stamped_cost hb
  · intro i hi
    have := Option.some.inj hi
    simpa [this] using stamped_cost (ht i)
  · intro i hi
    have h : i≠j := fun he => hi (congrArg some he.symm)
    simpa [h] using stamped_cost (ht i)

theorem mixed_floor {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {r : Ω → Hist → ℝ}
    {tag : Ω → Option Hist} {R : ℝ}
    (hp : ∀ i,0≤p i) (hu : ∑ i,p i = 1)
    (hs : ∀ i,deterministic_bills (r i) (tag i))
    (hr : ∀ j,∑ ω,p ω*r ω j ≤ R) :
    11/144 ≤ R := by
  have he := event_bill (D:=fun i => tag i=none) hp hu
      (fun i => (hs i).1) (fun i => (hs i).2.1) (base_bound hr)
  have hz : 0 ≤ mass p (fun i => tag i=none) := by
    unfold mass
    exact Finset.sum_nonneg fun i _ => by split <;> simp [hp]
  linarith only [he,hz]



theorem centroid_rigid {x y u v w z : ℝ}
    (h : x^2+y^2≤25) (hv : bill 6 x y u v w z ≤ 11/144) :
    x^2+y^2=25 ∧ 6*u=x ∧ 6*v=y ∧ 6*w= -x ∧ 6*z= -y := by
  have h₀ := complete 6 x y u v w z
  have ha := sq_nonneg (6*u-x)
  have hb := sq_nonneg (6*v-y)
  have hc := sq_nonneg (6*w+x)
  have hd := sq_nonneg (6*z+y)
  have eq : x^2+y^2=25 := by linarith
  have aa : 6*u-x=0 := sq_eq_zero_iff.mp (by linarith)
  have bb : 6*v-y=0 := sq_eq_zero_iff.mp (by linarith)
  have cc : 6*w+x=0 := sq_eq_zero_iff.mp (by linarith)
  have dd : 6*z+y=0 := sq_eq_zero_iff.mp (by linarith)
  exact ⟨eq,by linarith,by linarith,by linarith,by linarith⟩

theorem rectangle_misses {Ω : Type}
    (e : E) (f : Ω → F) (c : Ω → C) (w : Ω → W) (tag : Ω → Hist)
    (hfit : ∀ i,golden e (f i) (c i) (w i) (tag i))
    (hr : ∀ i k,∃ j,f j=f i ∧ c j=c k) :
    ∃ a,∀ i,tag i≠a := by
  by_contra! ht
  obtain ⟨a,ha⟩ := ht 0
  obtain ⟨b,hb⟩ := ht 1
  obtain ⟨d,hd⟩ := ht 2
  have h₀ := hfit a
  have h₁ := hfit b
  have h₂ := hfit d
  rw [ha] at h₀
  rw [hb] at h₁
  rw [hd] at h₂
  obtain ⟨j,hj,hk⟩ := hr b a
  have hf : eventF e (f j) := by rw [hj];exact miss1_forcesF h₁.1
  have hc : eventC (c j) := by
    rw [hk];exact miss0_forcesC (shared_group h₁.1 h₂.1) h₀.1
  exact gold_exclusion hf hc (hfit j)

theorem uniform_miss {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {tag : Ω → Hist}
    (hu : ∑ i,p i = 1)
    (hr : ∀ j,∑ i,p i*(if tag i=j then 31/144 else 1/144) ≤ 11/144) :
    ∀ j,mass p (fun i => tag i=j)=1/3 := by
  have h (j : Hist) : mass p (fun i => tag i=j) ≤ 1/3 := by
    have he : (∑ i,p i*(if tag i=j then 31/144 else 1/144)) =
        (∑ i,p i) / 144 + (30/144) * mass p (fun i => tag i=j) := by
      unfold mass
      rw [Finset.sum_div, Finset.mul_sum, ←Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      split <;> ring
    rw [hu] at he
    linarith only [he,hr j]
  have hu' : mass p (fun i => tag i=0) + mass p (fun i => tag i=1) +
             mass p (fun i => tag i=2) = 1 := by
    unfold mass
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,←hu]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hs : tag i=0 ∨ tag i=1 ∨ tag i=2 :=
      (by decide : ∀ j : Hist,j=0 ∨ j=1 ∨ j=2) (tag i)
    rcases hs with h'|h'|h' <;> simp [h']
  intro j
  have hs : j=0 ∨ j=1 ∨ j=2 := (by decide : ∀ i : Hist,i=0 ∨ i=1 ∨ i=2) j
  rcases hs with rfl|rfl|rfl <;> linarith only [hu',h 0,h 1,h 2]

theorem atom_cap {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {tag : Ω → Hist}
    (hp : ∀ i,0≤p i) (hu : ∑ i,p i = 1)
    (hr : ∀ j,∑ i,p i*(if tag i=j then 31/144 else 1/144) ≤ 11/144)
    (A : Ω → Prop) (ha : ∃ a,∀ i,A i → tag i≠a) :
    mass p A ≤ 2/3 := by
  obtain ⟨a,ha⟩ := ha
  have he : mass p (fun i => tag i = a) + mass p (fun i => tag i≠a) = 1 := by
    unfold mass
    rw [←Finset.sum_add_distrib,←hu]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : tag i=a <;> simp [h]
  linarith only [monotone_event hp ha, he, uniform_miss hu hr a]

end ThreeEBQ
end
#print axioms ThreeEBQ.label_table
#print axioms ThreeEBQ.nested_cut_iff
#print axioms ThreeEBQ.probe_coeff
#print axioms ThreeEBQ.strictly_positive
#print axioms ThreeEBQ.posterior
#print axioms ThreeEBQ.cell_formula
#print axioms ThreeEBQ.axes
#print axioms ThreeEBQ.letters
#print axioms ThreeEBQ.balance
#print axioms ThreeEBQ.incomparable
#print axioms ThreeEBQ.width4
#print axioms ThreeEBQ.distinct_letters
#print axioms ThreeEBQ.monochrome_row
#print axioms ThreeEBQ.two_points
#print axioms ThreeEBQ.slots
#print axioms ThreeEBQ.separation01
#print axioms ThreeEBQ.row0
#print axioms ThreeEBQ.separation02
#print axioms ThreeEBQ.forcedAC
#print axioms ThreeEBQ.no_paste
#print axioms ThreeEBQ.miss1_forcesF
#print axioms ThreeEBQ.miss0_forcesC
#print axioms ThreeEBQ.shared_group
#print axioms ThreeEBQ.bad_cross
#print axioms ThreeEBQ.complete
#print axioms ThreeEBQ.small_signal
#print axioms ThreeEBQ.one_split
#print axioms ThreeEBQ.both_split
#print axioms ThreeEBQ.five_valid
#print axioms ThreeEBQ.shrinkage
#print axioms ThreeEBQ.public_floor
#print axioms ThreeEBQ.matched_payoff
#print axioms ThreeEBQ.two_labels
#print axioms ThreeEBQ.sites
#print axioms ThreeEBQ.support4
#print axioms ThreeEBQ.track_hit
#print axioms ThreeEBQ.high_uses_both
#print axioms ThreeEBQ.high_mono
#print axioms ThreeEBQ.high_exact
#print axioms ThreeEBQ.bounded_or_gold
#print axioms ThreeEBQ.gold_exclusion
#print axioms ThreeEBQ.monotone_event
#print axioms ThreeEBQ.positive_event
#print axioms ThreeEBQ.base_bound
#print axioms ThreeEBQ.tilted_bound
#print axioms ThreeEBQ.event_bill
#print axioms ThreeEBQ.large_classes
#print axioms ThreeEBQ.local_separation
#print axioms ThreeEBQ.pass322
#print axioms ThreeEBQ.pass232
#print axioms ThreeEBQ.pass224
#print axioms ThreeEBQ.easy222
#print axioms ThreeEBQ.incompatible
#print axioms ThreeEBQ.first_seam
#print axioms ThreeEBQ.second_seam
#print axioms ThreeEBQ.ordinary_cost
#print axioms ThreeEBQ.stamped_cost
#print axioms ThreeEBQ.ordinary_schedule
#print axioms ThreeEBQ.stamped_schedule
#print axioms ThreeEBQ.mixed_floor
#print axioms ThreeEBQ.centroid_rigid
#print axioms ThreeEBQ.rectangle_misses
#print axioms ThreeEBQ.uniform_miss
#print axioms ThreeEBQ.atom_cap
