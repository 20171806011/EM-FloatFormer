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
namespace TypedEBQ
open Real MeasureTheory Set

section Core
variable {H A B W : Type} [Fintype B] [DecidableEq W]

def vocabulary (C : Finset (A × (B → W))) :=
  C.biUnion fun x => Finset.univ.image x.2

def covers (ok : H → A → Prop) (row : H → A → B → W)
    (C : Finset (A × (B → W))) (h : H) :=
  ∃ x ∈ C, ok h x.1 ∧ row h x.1 = x.2

def realized (ok : H → A → Prop) (row : H → A → B → W) (G : Set H)
    (M L : ℕ) :=
  ∃ (encode : H → Fin M) (selectA : Fin M → A)
    (packW : Fin M → B → Fin L) (decode : Fin L → W),
    ∀ h ∈ G, ok h (selectA (encode h)) ∧
       ∀ b, decode (packW (encode h) b) = row h (selectA (encode h)) b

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

theorem decoder_bound {M L : ℕ} (act : Fin M → A)
    (packW : Fin M → B → Fin L) (decode : Fin L → W) [DecidableEq A] :
    (vocabulary (Finset.univ.image (fun z => (act z,decode ∘ packW z)))).card ≤ L := by
  have h : vocabulary (Finset.univ.image (fun z => (act z,decode ∘ packW z)))
      ⊆ Finset.univ.image decode := by
    intro w hw
    obtain ⟨x,hx,hw'⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hw'
    exact Finset.mem_image.mpr ⟨packW z b,Finset.mem_univ _,rfl⟩
  exact (Finset.card_le_card h).trans (Finset.card_image_le.trans (by simp))

theorem typed_cut_iff [Nonempty A] [Nonempty W]
    (ok : H → A → Prop) (row : H → A → B → W) (G : Set H)
    {M L : ℕ} (hm : 0<M) (hl : 0<L) :
    realized ok row G M L ↔
      ∃ C : Finset (A × (B → W)), C.card ≤ M ∧ (vocabulary C).card ≤ L ∧
        ∀ h ∈ G, covers ok row C h := by
  classical
  constructor
  · rintro ⟨e,f,s,d,he⟩
    refine ⟨Finset.univ.image (fun z => (f z,d ∘ s z)),
      Finset.card_image_le.trans (by simp),decoder_bound f s d,?_⟩
    intro h hh
    exact ⟨_,Finset.mem_image.mpr ⟨e h,Finset.mem_univ _,rfl⟩,(he h hh).1,
      funext fun b => ((he h hh).2 b).symm⟩
  · rintro ⟨C,hC,hL,hG⟩
    obtain ⟨e,f,he⟩ := label_table C hm hC
    obtain ⟨s,d,hs⟩ := label_table (vocabulary C) hl hL
    have pick (h : H) : ∃ x : A × (B → W),
        h ∈ G → x ∈ C ∧ ok h x.1 ∧ row h x.1 = x.2 := by
      by_cases hg : h ∈ G
      · obtain ⟨x,hx,hy⟩ := hG h hg
        exact ⟨x,fun _ => ⟨hx,hy⟩⟩
      · exact ⟨Classical.ofNonempty,fun hx => (hg hx).elim⟩
    choose x hx using pick
    refine ⟨fun h => e (x h), fun z => (f z).1, fun z b => s ((f z).2 b),d,?_⟩
    intro h hh
    obtain ⟨hc,ho,hr⟩ := hx h hh
    dsimp
    rw [he _ hc]
    refine ⟨ho,?_⟩
    intro b
    rw [hr]
    exact hs _ (Finset.mem_biUnion.mpr
      ⟨x h,hc,Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩⟩)

theorem symbols_union {T : Type} [DecidableEq T]
    (word : T × B → W) (hin : Function.Injective word) (tags : Finset T)
    (C : Finset (A × (B → W)))
    (h : ∀ t ∈ tags, ∃ a, (a,fun b => word (t,b)) ∈ C) :
    tags.card * Fintype.card B ≤ (vocabulary C).card := by
  rw [← Finset.card_univ, ←Finset.card_product]
  apply Finset.card_le_card_of_injOn word
  · rintro ⟨t,b⟩ ht
    obtain ⟨a,ha⟩ := h t (Finset.mem_product.mp ht).1
    exact Finset.mem_biUnion.mpr ⟨_,ha,Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩⟩
  · exact hin.injOn

end Core

section Average
variable {Ω Q : Type} [Fintype Ω] [Fintype Q]

theorem missing_mass (p I : Ω → ℝ) (c : ℝ) (hp : ∑ i,p i = 1) :
    c * (1 - ∑ i,p i * I i) = ∑ i,p i * (c * (1-I i)) := by
  calc
    _ = c * ((∑ i,p i) - ∑ i,p i * I i) := by rw [hp]
    _ = _ := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)

theorem interchange (p : Ω → ℝ) (w : Q → ℝ) (r : Ω → Q → ℝ) :
    ∑ i,p i * ∑ q,w q * r i q = ∑ q,w q * ∑ i,p i * r i q := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun i _ => by ring))

theorem common_design_lower (p I : Ω → ℝ) (w : Q → ℝ) (r : Ω → Q → ℝ)
    (c R : ℝ) (hp : ∑ i,p i = 1) (hw : ∑ q,w q = 1)
    (hp' : ∀ i,0≤p i) (hw' : ∀ q,0≤w q)
    (hs : ∀ i,c * (1-I i) ≤ ∑ q,w q * r i q)
    (hr : ∀ q, ∑ i,p i * r i q ≤ R) :
    c * (1 - ∑ i,p i * I i) ≤ R := by
  rw [missing_mass p I c hp]
  calc
    _ ≤ ∑ i,p i * ∑ q,w q * r i q :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs i) (hp' i)
    _ = ∑ q,w q * ∑ i,p i * r i q := interchange p w r
    _ ≤ ∑ q,w q * R :=
      Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hr q) (hw' q)
    _ = R := by rw [← Finset.sum_mul, hw, one_mul]

theorem common_design_upper (p I r : Ω → ℝ) (C u : ℝ) (hp : ∑ i,p i = 1)
    (hp' : ∀ i,0≤p i) (hc : 0≤C) (hi : u ≤ ∑ i,p i * I i)
    (hr : ∀ i,r i ≤ C * (1-I i)) :
    ∑ i,p i * r i ≤ C * (1-u) := by
  calc
    _ ≤ ∑ i,p i * (C * (1-I i)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr i) (hp' i)
    _ = C * (1 - ∑ i,p i * I i) := (missing_mass p I C hp).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hi]) hc

theorem seed_coverage [DecidableEq Q] (p : Ω → ℝ) (hits : Ω → Finset Q)
    (u n : ℝ) (hp : ∑ i,p i = 1) (hp' : ∀ i,0≤p i)
    (hn : ∀ i,((hits i).card:ℝ) ≤ n)
    (hu : ∀ q, u ≤ ∑ i,if q ∈ hits i then p i else 0) :
    Fintype.card Q * u ≤ n := by
  calc
    _ = ∑ _ : Q,u := by simp
    _ ≤ ∑ q, ∑ i,if q ∈ hits i then p i else 0 := Finset.sum_le_sum (fun q _ => hu q)
    _ = ∑ i, ((hits i).card:ℝ)*p i := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter]
      simp
    _ ≤ ∑ i,n * p i := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hn i) (hp' i))
    _ = n := by rw [←Finset.mul_sum,hp,mul_one]

end Average

def sign (b : Bool) : ℝ := if b then 1 else -1

def digit (u : Option Bool) : Option ℝ := u.map (fun b => sign b/2)

def gap : Option Bool → Option ℝ → ℝ
  | none, none => 0
  | none, some x => x^2 + 1/8
  | some _, none => 1/8
  | some b, some x => (x-sign b/2)^2

def bill (g m : ℝ) : Option ℝ → ℝ
  | none => g - 1/8
  | some x => g - 2*m*x + x^2

theorem scored_active (g : ℝ) (b : Bool) (r : Option ℝ) :
    bill g (sign b/2) r - (g-1/4) = gap (some b) r := by
  cases b <;> cases r <;> simp [bill,gap,sign] <;> ring

theorem scored_silent (g : ℝ) (r : Option ℝ) :
    bill g 0 r - (g-1/8) = gap none r := by
  cases r <;> simp [bill,gap]

theorem blank_cost (g : ℝ) (r : Option ℝ) :
    1/8 ≤ bill g 0 r - (g-1/4) := by
  cases r with
  | none => unfold bill; linarith
  | some x => unfold bill; linarith [sq_nonneg x]

theorem no_cost (u : Option Bool) : gap u (digit u) = 0 := by
  cases u <;> simp [digit,gap]

theorem zero_iff (u : Option Bool) (r : Option ℝ) :
    gap u r = 0 ↔ r = digit u := by
  cases u <;> cases r <;> simp [digit,gap]
  · exact ne_of_gt (by positivity)
  · exact sub_eq_zero

theorem gap_nonneg (u : Option Bool) (r : Option ℝ) : 0 ≤ gap u r := by
  cases u <;> cases r <;> simp [gap] <;> positivity

theorem cost_ceiling (u v : Option Bool) : gap u (digit v) ≤ 1 := by
  cases u with
  | none => cases v with
    | none => norm_num [gap,digit]
    | some b => cases b <;> norm_num [gap,digit,sign]
  | some b => cases v with
    | none => norm_num [gap,digit]
    | some b' => cases b <;> cases b' <;> norm_num [gap,digit,sign]

theorem silent_ceiling (g : ℝ) (v : Option Bool) :
    bill g 0 (digit v) - (g-1/4) ≤ 1 := by
  cases v with
  | none => simp [bill,digit];linarith
  | some b => cases b <;> simp [bill,digit,sign] <;> linarith

theorem pair_cost {u v : Option Bool} (h : u ≠ v) (r : Option ℝ) :
    1/8 ≤ gap u r + gap v r := by
  cases r with
  | none =>
    cases u <;> cases v <;> norm_num [gap] at *
  | some x =>
    cases u with
    | none =>
      have hh := gap_nonneg v (some x)
      rw [gap]
      linarith [sq_nonneg x]
    | some b => cases v with
      | none =>
        have hh := gap_nonneg (some b) (some x)
        unfold gap at hh ⊢
        linarith [sq_nonneg x]
      | some c =>
        cases b <;> cases c <;> simp [sign,gap] at * <;> nlinarith [sq_nonneg x]

section Words
variable {I : Type}

abbrev Mask (I : Type) := I → Bool
abbrev Profile (I : Type) (R : Type) := Bool → Mask I → Option R
abbrev Tag (I : Type) := (Bool × I) × Bool

def oracle (t : Tag I) : Profile I Bool := fun intrinsic s =>
  if intrinsic && !t.1.1 then none else some (t.2 == s t.1.2)

def part (r : Profile I ℝ) (t : Tag I) (s : Mask I) :=
  gap (oracle t false s) (r false s) + gap (oracle t true s) (r true s)

theorem part_nonneg (r : Profile I ℝ) (t : Tag I) (s : Mask I) :
    0≤part r t s :=
  add_nonneg (gap_nonneg _ _) (gap_nonneg _ _)

theorem pair_part (r : Profile I ℝ) (x y : Tag I) (s : Mask I)
    (h : oracle x false s ≠ oracle y false s ∨ oracle x true s ≠ oracle y true s) :
    1/8 ≤ part r x s + part r y s := by
  unfold part
  rcases h with h | h
  · linarith only [pair_cost h (r false s),gap_nonneg (oracle x true s) (r true s),
      gap_nonneg (oracle y true s) (r true s)]
  · linarith only [pair_cost h (r true s),gap_nonneg (oracle x false s) (r false s),
      gap_nonneg (oracle y false s) (r false s)]

def flipMask [DecidableEq I] (i : I) (s : Mask I) : Mask I :=
  fun j => if j=i then !(s j) else s j

theorem flip_inv [DecidableEq I] (i : I) :
    Function.Involutive (flipMask i) := by
  intro s
  funext j
  by_cases h : j=i <;> simp [flipMask,h]

theorem detect [DecidableEq I] (x y : Tag I) (s : Mask I) (h : x≠y) :
    (oracle x false s ≠ oracle y false s ∨ oracle x true s ≠ oracle y true s) ∨
    (oracle x false (flipMask x.1.2 s) ≠ oracle y false (flipMask x.1.2 s) ∨
     oracle x true (flipMask x.1.2 s) ≠ oracle y true (flipMask x.1.2 s)) := by
  rcases x with ⟨⟨d,i⟩,b⟩
  rcases y with ⟨⟨e,j⟩,c⟩
  by_cases hij : j=i
  · subst j
    left
    cases b <;> cases c <;> cases d <;> cases e <;> cases hs : s i <;>
      simp [oracle,hs] at *
  · by_cases hw : b == s i ↔ c == s j
    · right; left
      cases b <;> cases c <;> cases hi : s i <;> cases hj : s j <;>
        simp [oracle,flipMask,hij,hi,hj] at *
    · left; left
      cases b <;> cases c <;> cases hi : s i <;> cases hj : s j <;>
        simp [oracle,hi,hj] at *

theorem oracle_injective : Function.Injective (oracle (I:=I)) := by
  classical
  intro x y he
  by_contra h
  have := detect x y (fun _ => false) h
  simp [he] at this

variable [Fintype I] [DecidableEq I]

def score (r : Profile I ℝ) (x : Tag I) := ∑ s, part r x s

theorem score_nonneg (r : Profile I ℝ) (x : Tag I) : 0 ≤ score r x :=
  Finset.sum_nonneg fun s _ => part_nonneg r x s

theorem separated (r : Profile I ℝ) (x y : Tag I) (h : x≠y) :
    (Fintype.card (Mask I):ℝ) ≤ 16 * (score r x + score r y) := by
  classical
  let e : Mask I ≃ Mask I := Function.Involutive.toPerm _ (flip_inv x.1.2)
  let f := fun s => part r x s + part r y s
  have hp : ∀ s, 1/8 ≤ f s + f (e s) := by
    intro s
    rcases detect x y s h with ha|hb
    · exact le_add_of_le_of_nonneg (pair_part r x y s ha)
        (add_nonneg (part_nonneg _ _ _) (part_nonneg _ _ _))
    · exact le_add_of_nonneg_of_le (add_nonneg (part_nonneg _ _ _) (part_nonneg _ _ _))
        (pair_part r x y _ hb)
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun s _ => hp s)
  have he := Fintype.sum_equiv e (fun s => f (e s)) f (fun _ => rfl)
  rw [Finset.sum_add_distrib,he,Finset.sum_const, Finset.card_univ,nsmul_eq_mul] at hs
  have hf : ∑ s,f s = score r x + score r y := Finset.sum_add_distrib
  rw [hf] at hs
  linarith

def decoded [Nonempty I] (r : Profile I ℝ) : Tag I :=
  Classical.choose (Finset.exists_min_image Finset.univ (score r) Finset.univ_nonempty)

theorem charged_word [Nonempty I] (r : Profile I ℝ) (x : Tag I) (h : decoded r ≠ x) :
    (Fintype.card (Mask I):ℝ) ≤ 32 * score r x := by
  have hs : score r (decoded r) ≤ score r x :=
    (Classical.choose_spec (Finset.exists_min_image Finset.univ (score r)
        Finset.univ_nonempty)).2 x (Finset.mem_univ x)
  linarith only [hs,separated r (decoded r) x h]

theorem charged_row [Nonempty I] (r : Bool → Profile I ℝ) (t : Bool × I)
    (h : ¬ ∀ b,decoded (r b) = (t,b)) :
    (Fintype.card (Mask I):ℝ) ≤ 32 * ∑ b,score (r b) (t,b) := by
  obtain ⟨b,hb⟩ := not_forall.mp h
  exact (charged_word (r b) (t,b) hb).trans
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f:=fun j => score (r j) (t,j))
      (fun i _=>score_nonneg _ _) (Finset.mem_univ b)) (by norm_num))

end Words

section Moments
variable {I : Type} [Fintype I] [DecidableEq I]

theorem flip_sign (b : Bool) : sign (!b) = -sign b := by
  cases b <;> norm_num [sign]

theorem sign_prod (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

theorem odd_sum (f : Mask I → ℝ) (e : Mask I ≃ Mask I)
    (h : ∀ x, f (e x) = -f x) : ∑ x,f x = 0 := by
  have he := Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl)
  simp only [h,Finset.sum_neg_distrib] at he
  linarith

theorem sign_sum (i : I) : ∑ x : Mask I,sign (x i) = 0 := by
  apply odd_sum _ (Function.Involutive.toPerm _ (flip_inv i))
  intro x
  change sign (flipMask i x i) = -sign (x i)
  simp [flipMask,flip_sign]

theorem sign_orthogonal (i j : I) :
    ∑ x : Mask I, sign (x i) * sign (x j) =
      if i=j then (Fintype.card (Mask I):ℝ) else 0 := by
  by_cases h : j=i
  · subst j
    simp [sign_prod]
  · rw [ite_eq_right (Ne.symm h)]
    apply odd_sum _ (Function.Involutive.toPerm _ (flip_inv i))
    intro x
    change sign (flipMask i x i) * sign (flipMask i x j) = -(sign (x i)*sign (x j))
    simp [flipMask,h,flip_sign]

def coherent (s x : Mask I) : ℝ := ∑ j,sign (s j)*sign (x j)

theorem coherent_zero (s : Mask I) : ∑ x,coherent s x = 0 := by
  unfold coherent
  rw [Finset.sum_comm]
  simp [←Finset.mul_sum,sign_sum]

theorem coherent_proj (i : I) (s : Mask I) :
    ∑ x : Mask I,sign (x i)*coherent s x =
      sign (s i)*Fintype.card (Mask I) := by
  unfold coherent
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j,sign (s j)*∑ x : Mask I,sign (x i)*sign (x j) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by simp [sign_orthogonal]

theorem coherent_square (s : Mask I) :
    ∑ x,coherent s x ^ 2 =
      (Fintype.card I:ℝ)*Fintype.card (Mask I) := by
  calc
    _ = ∑ x : Mask I,∑ j,sign (s j)*(sign (x j)*coherent s x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [pow_two]
      conv_lhs => lhs; unfold coherent
      simp only [Finset.sum_mul,mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [←Finset.mul_sum,coherent_proj]
      simp only [←mul_assoc,sign_prod,one_mul]
      simp

def reverseAll (x : Mask I) : Mask I := fun j => !(x j)

omit [Fintype I] [DecidableEq I] in
theorem reverse_inv : Function.Involutive (reverseAll (I:=I)) := by
  intro s; funext j; simp [reverseAll]

theorem coherent_odd (i : I) (s : Mask I) :
    ∑ x : Mask I,sign (x i)*coherent s x ^ 2 = 0 := by
  apply odd_sum _ (Function.Involutive.toPerm _ reverse_inv)
  intro x
  change sign (reverseAll x i)*coherent s (reverseAll x) ^ 2 = -(sign (x i)*coherent s x ^ 2)
  have hs : coherent s (reverseAll x) = -coherent s x := by
    simp [coherent,reverseAll,flip_sign]
  rw [hs]
  simp [reverseAll,flip_sign]

def density (i : I) (b : Bool) (x : Mask I) : ℝ :=
  1 + sign b / 2 * sign (x i)

omit [Fintype I] [DecidableEq I] in
theorem bsc_likelihood (i : I) (b : Bool) (x : Mask I) :
    density i b x / 2 = if x i = b then 3/4 else 1/4 := by
  cases b <;> cases hx : x i <;> norm_num [density,sign,hx]

theorem bsc_sum (i : I) (b : Bool) :
    ∑ x,density i b x = (Fintype.card (Mask I):ℝ) := by
  unfold density
  rw [Finset.sum_add_distrib,←Finset.mul_sum,sign_sum]
  simp

theorem posterior_mean (i : I) (b : Bool) (s : Mask I) :
    ∑ x,density i b x*coherent s x =
      sign (b == s i) / 2 * (Fintype.card (Mask I):ℝ) := by
  unfold density
  simp only [add_mul,one_mul,mul_assoc,Finset.sum_add_distrib,coherent_zero,
    ←Finset.mul_sum,coherent_proj]
  cases b <;> cases hx : s i <;> norm_num [sign]

theorem posterior_second (i : I) (b : Bool) (s : Mask I) :
    ∑ x,density i b x*coherent s x ^ 2 =
      (Fintype.card I:ℝ)*Fintype.card (Mask I) := by
  unfold density
  simp only [add_mul,one_mul,mul_assoc,Finset.sum_add_distrib,coherent_square,
    ←Finset.mul_sum,coherent_odd,mul_zero,add_zero]

end Moments

section Joint
variable {I H A : Type} [Fintype I] [DecidableEq I] [Nonempty I]

def blankPart (g : ℝ) (d : Bool) (r : Profile I ℝ) (s : Mask I) :=
   (bill g 0 (r false s) - (g-1/4)) + (bill g 0 (r true s) - (if d then g-1/4 else g-1/8))

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem blank_part_lower (g : ℝ) (d : Bool) (r : Profile I ℝ) (s : Mask I) :
    1/8 ≤ blankPart g d r s := by
  unfold blankPart
  apply le_add_of_le_of_nonneg (blank_cost _ _)
  cases d
  · simp only [Bool.false_eq_true,↓reduceIte,scored_silent]
    exact gap_nonneg _ _
  · exact le_trans (by norm_num : (0:ℝ)≤1/8) (blank_cost _ _)

def totalBill (g : ℝ) (active : Bool) (t : Bool × I) (r : Bool → Profile I ℝ) :=
  if active then ∑ b,score (r b) (t,b) else ∑ b,∑ s,blankPart g t.1 (r b) s

omit [Nonempty I] in
theorem empty_table (g : ℝ) (t : Bool × I) (r : Bool → Profile I ℝ) :
    (Fintype.card (Mask I):ℝ) ≤ 32 * totalBill g false t r := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun (b : Bool) _ =>
    Finset.sum_le_sum (s:=Finset.univ)
      (fun (s : Mask I) _ => blank_part_lower g t.1 (r b) s))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_bool, Nat.cast_ofNat] at hh
  simp only [totalBill, Bool.false_eq_true,↓reduceIte]
  linarith only [hh,Nat.cast_nonneg (α:=ℝ) (Fintype.card (Mask I))]

theorem one_table_all_queries {M L : ℕ} (g : ℝ)
    (ok : H → A → Bool) (ty : H → A → Bool × I)
    (e : H → Fin M) (a : Fin M → A) (w : Fin M → Bool → Fin L)
    (r : Fin L → Profile I ℝ) :
    ∃ C : Finset (A × (Bool → Tag I)), C.card ≤ M ∧ (vocabulary C).card ≤ L ∧
    ∀ h, ¬covers (fun h a => ok h a = true) (fun h a b => (ty h a,b)) C h →
      (Fintype.card (Mask I):ℝ) ≤
      32 * totalBill g (ok h (a (e h))) (ty h (a (e h))) (r ∘ w (e h)) := by
  classical
  let dec := decoded ∘ r
  refine ⟨Finset.univ.image (fun z => (a z,dec ∘ w z)),
    Finset.card_image_le.trans (by simp),decoder_bound a w dec,?_⟩
  intro h hh
  cases ha : ok h (a (e h))
  · exact empty_table _ _ _
  · apply charged_row
    intro hw
    exact hh ⟨_, Finset.mem_image.mpr ⟨e h,Finset.mem_univ _,rfl⟩, ha,
      funext fun b => (hw b).symm⟩

theorem row_normalization {n v : ℝ} (hn : 0<n) (hv : n≤32*v) :
    1/128 ≤ v/(4*n) := by
  rw [le_div_iff₀ (by positivity)]
  linarith only [hv]

end Joint

section Geometry
variable {H C T : Type} [DecidableEq H]

theorem count_union (S : Finset C) (f : C → Finset H)
    (g : ℕ) (hf : ∀ j ∈ S,(f j).card ≤ g) :
    (S.biUnion f).card ≤ g*S.card := by
  calc
    _ ≤ ∑ j ∈ S,(f j).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ S,g := Finset.sum_le_sum hf
    _ = _ := by simp [Nat.mul_comm]

theorem segment_arithmetic {m p g a b x n : ℕ}
    (hg : 2≤g) (hm : a+b≤m)
    (h₁ : x ≤ g*a) (h₂ : x ≤ 2*g^2*p) (h₃ : n ≤ x+2*b) :
    n ≤ g*m ∧ n ≤ 2*m + 2*g*(g-2)*p := by
  constructor
  · have h := Nat.mul_le_mul_right b hg
    nlinarith only [h₁,h₃,h,Nat.mul_le_mul_left g hm]
  · apply le_of_mul_le_mul_left _ (by omega : 0<g)
    calc
      g*n ≤ g*(x+2*b) := Nat.mul_le_mul_left g h₃
      _ = 2*x+(g-2)*x + 2*g*b := by
        rw [←Nat.add_mul, Nat.add_sub_cancel' hg]
        ring
      _ ≤ 2*(g*a)+(g-2)*(2*g^2*p)+2*g*b := by
        gcongr
      _ = g*(2*(a+b)+2*g*(g-2)*p) := by ring
      _ ≤ _ := by gcongr

theorem two_caps [DecidableEq C] (S : Finset C) (f : C → Finset H)
    (palette : Finset T) (row : T → Finset H)
    {m p g : ℕ} (hg : 2≤g) (hm : S.card≤m) (hp : palette.card≤p)
    (h₁ : ∀ j ∈ S,(f j).card≤g)
    (h₂ : ∀ t ∈ palette,(row t).card≤2*g^2)
    (h₃ : ∀ j ∈ S, 2<(f j).card → f j ⊆ palette.biUnion row) :
    (S.biUnion f).card≤g*m ∧ (S.biUnion f).card≤2*m+2*g*(g-2)*p := by
  let A := S.filter fun j => 2<(f j).card
  let D := S.filter fun j => ¬ 2<(f j).card
  have hd : A.card+D.card≤m :=
    (Finset.card_filter_add_card_filter_not (s:=S) (fun j => 2<(f j).card)).le.trans hm
  have hx : (A.biUnion f).card ≤ g*A.card :=
    count_union _ _ _ fun j hj => h₁ j (Finset.mem_filter.mp hj).1
  have hy : (A.biUnion f).card ≤ 2*g^2*p := by
    have hey : A.biUnion f ⊆ palette.biUnion row := by
      intro h hh
      obtain ⟨j,hj,hhj⟩ := Finset.mem_biUnion.mp hh
      exact h₃ _ (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2 hhj
    exact (Finset.card_le_card hey).trans ((count_union _ _ _ h₂).trans (Nat.mul_le_mul_left _ hp))
  apply segment_arithmetic hg hd hx hy
  have hs : S.biUnion f ⊆ (A.biUnion f) ∪ (D.biUnion f) := by
    intro h hh
    obtain ⟨j,hj,hhj⟩ := Finset.mem_biUnion.mp hh
    by_cases h : 2<(f j).card
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨j,Finset.mem_filter.mpr ⟨hj,h⟩,hhj⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨j,Finset.mem_filter.mpr ⟨hj,h⟩,hhj⟩)
  have hn := count_union D f 2 (fun _ ht => not_lt.mp (Finset.mem_filter.mp ht).2)
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hn _))

end Geometry

section Palette
variable {H A T : Type} [DecidableEq H] [DecidableEq T]
abbrev Slot (A T : Type) := A × (Bool → T × Bool)
def regular (j : Slot A T) := j.2 = (fun b => ((j.2 false).1,b))
def usable (f : A → T → Finset H) (j : Slot A T) : Finset H := by
  classical
  exact if regular j then f j.1 (j.2 false).1 else ∅

omit [DecidableEq H] [DecidableEq T] in
theorem regular_iff (f : A → T → Finset H) (j : Slot A T) (h : H) :
    h ∈ usable f j ↔ ∃ t, h ∈ f j.1 t ∧ j.2 = (fun b => (t,b)) := by
  classical
  unfold usable regular
  constructor
  · split
    · rename_i he
      intro hm
      exact ⟨_,hm,he⟩
    · simp
  · rintro ⟨t,hm,he⟩
    simp [he,hm]

theorem active_tags (C : Finset (Slot A T)) :
    2 * ((C.filter (fun j => j.2 = (fun b => ((j.2 false).1,b)))).image
      (fun j => (j.2 false).1)).card ≤ (vocabulary C).card := by
  rw [Nat.mul_comm,← Fintype.card_bool]
  apply symbols_union id Function.injective_id
  intro t ht
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
  refine ⟨j.1,?_⟩
  obtain ⟨hj,he⟩ := Finset.mem_filter.mp hj
  show (j.1, fun b => ((j.2 false).1,b)) ∈ C
  rw [← he]
  exact hj

theorem charged_geometry [DecidableEq A] [Fintype T] (C : Finset (Slot A T))
    (f : A → T → Finset H) (block : T → Finset H)
    {g M L : ℕ} (hg : 2≤g) (hm : C.card≤ M) (hl : (vocabulary C).card≤L)
    (hc : ∀ a t,(f a t).card≤g)
    (hb : ∀ t,(block t).card≤2*g^2)
    (hw : ∀ a t,2<(f a t).card → f a t ⊆ block t) :
    (C.biUnion (usable f)).card ≤ g*M ∧
    (C.biUnion (usable f)).card ≤ 2*M+2*g*(g-2)*min (Fintype.card T) (L/2) := by
  classical
  let active := (C.filter (fun j => j.2 = (fun b => ((j.2 false).1,b)))).image
    (fun j => (j.2 false).1)
  have hh : active.card ≤ min (Fintype.card T) (L/2) := by
    apply le_min (Finset.card_le_univ _)
    have h : 2*active.card≤L := (active_tags C).trans hl
    omega
  apply two_caps C (usable f) active block hg hm hh
  · intro j _
    unfold usable
    split
    · exact hc _ _
    · simp
  · exact fun t _ => hb t
  · intro j hj
    unfold usable
    split
    · rename_i he
      intro hj'
      have ht : (j.2 false).1 ∈ active :=
        Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj,he⟩, rfl⟩
      exact fun _ hm => Finset.mem_biUnion.mpr ⟨_,ht,hw _ _ hj' hm⟩
    · simp

end Palette

theorem frontier_equiv {M P g : ℕ} (hg : 2≤g) (hp : P≤2*g) :
    4*g^3 ≤ 2*M + 2*g*(g-2)*P ↔
      2*g*P + g^2*(2*g-P) ≤ M := by
  have h :
      2*(2*g*P + g^2*(2*g-P)) + 2*g*(g-2)*P = 4*g^3 := by
    zify [hg,hp]
    ring
  omega

theorem wide_floor {M g : ℕ} (hg : 0<g) :
    4*g^3 ≤ g*M ↔ 4*g^2≤M := by
  rw [show 4*g^3 = g*(4*g^2) by ring]
  exact Nat.mul_le_mul_left_iff hg

theorem coverage_identity (M P g : ℝ) :
    2*g^2*P + 2*(M-2*g*P) = 2*M+2*g*(g-2)*P := by ring

theorem envelope {M P g : ℝ} (hg : 2≤g) :
    min (g*M) (2*M+2*g*(g-2)*P) =
      if M≤2*g*P then g*M else 2*g^2*P+2*(M-2*g*P) := by
  rw [coverage_identity]
  split
  · rename_i h
    exact min_eq_left (by nlinarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hg)])
  · rename_i h
    exact min_eq_right (by nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h) (sub_nonneg.mpr hg)])

theorem common_split {g u R : ℝ} (hg : 3≤g)
    (hu : 4*g^3*u ≤ 2*(4*g^2)+2*g*(g-2)*2)
    (hr : (1-u)/128 ≤ R) : 1/576 ≤ R := by
  have hz : 0<g := by linarith
  have h₁ : 27*g-18 ≤ 7*g^2 := by
    linarith only [mul_nonneg (by linarith : 0≤g-3) (by linarith : 0≤7*g-6)]
  have h₂ : u ≤ 7/9 := by
    apply le_of_mul_le_mul_left _ (pow_pos hz 3)
    linarith only [hu,mul_le_mul_of_nonneg_right h₁ hz.le]
  linarith only [h₂,hr]

theorem tolerant_floor {g R u M : ℝ} (hg : 3≤g)
    (hu : 4*g^3*u ≤ 2*M+2*g*(g-2)*2)
    (hr : (1-u)/128 ≤ R) (he : R≤1/1024) :
    7*g^3/4-2*g*(g-2) ≤ M := by
  have hh : 7/8 ≤ u := by linarith
  linarith only [hu,mul_le_mul_of_nonneg_right hh (pow_nonneg (by linarith : 0≤g) 3)]

section Deficit
variable {I A H : Type}

def footprint [Fintype H] [DecidableEq I]
    (ok : H → A → Bool) (ty : H → A → Bool × I) (a : A) (t : Bool × I) :=
  Finset.univ.filter fun h => ok h a = true ∧ ty h a=t

theorem footprint_iff [Fintype H] [DecidableEq H] [DecidableEq I]
    (ok : H → A → Bool) (ty : H → A → Bool × I)
    (C : Finset (Slot A (Bool × I))) (h : H) :
    covers (fun h a => ok h a = true) (fun h a b => (ty h a,b)) C h ↔
      h ∈ C.biUnion (usable (footprint ok ty)) := by
  constructor
  · rintro ⟨j,hj,ho,hj'⟩
    exact Finset.mem_biUnion.mpr ⟨j,hj, (regular_iff _ _ _).mpr
      ⟨ty h j.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho,rfl⟩,hj'.symm⟩⟩
  · intro hh
    obtain ⟨j,hj,hh'⟩ := Finset.mem_biUnion.mp hh
    obtain ⟨t,hf,he⟩ := (regular_iff _ _ _).mp hh'
    obtain ⟨_,ho,ht⟩ := Finset.mem_filter.mp hf
    exact ⟨j,hj,ho,by simp only [he,ht]⟩

variable [Fintype I] [DecidableEq I]

theorem total_nonneg (g : ℝ) (active : Bool) (t : Bool × I) (r : Bool → Profile I ℝ) :
    0 ≤ totalBill g active t r := by
  cases active <;> simp only [totalBill, Bool.false_eq_true, ↓reduceIte]
  · exact Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun s _ =>
      le_trans (by norm_num : (0:ℝ) ≤ 1/8) (blank_part_lower g t.1 (r b) s)
  · exact Finset.sum_nonneg fun b _ => score_nonneg (r b) (t,b)

variable [Fintype H] [DecidableEq H] [DecidableEq A] [Nonempty I]

theorem deterministic_deficit {g M L : ℕ}
    (ok : H → A → Bool) (ty : H → A → Bool × I) (block : Bool × I → Finset H)
    (hg : 2≤g) (hi : Fintype.card I = g)
    (hc : ∀ a t,(footprint ok ty a t).card≤g)
    (hb : ∀ t,(block t).card≤2*g^2)
    (hw : ∀ a t,2<(footprint ok ty a t).card → footprint ok ty a t ⊆ block t)
    (e : H → Fin M) (a : Fin M → A) (w : Fin M → Bool → Fin L)
    (r : Fin L → Profile I ℝ) :
    ∃ G : Finset H,
      G.card ≤ min (g*M) (2*M+2*g*(g-2)*min (2*g) (L/2)) ∧
      ∀ h,(Fintype.card (Mask I):ℝ)*(1-(if h∈G then 1 else 0)) ≤
        32 * totalBill g (ok h (a (e h))) (ty h (a (e h))) (r ∘ w (e h)) := by
  obtain ⟨C,hM,hL,hbad⟩ := one_table_all_queries (g:ℝ) ok ty e a w r
  let G := C.biUnion (usable (footprint ok ty))
  have hp := charged_geometry C (footprint ok ty) block hg hM hL hc hb hw
  rw [Fintype.card_prod, Fintype.card_bool,hi] at hp
  refine ⟨G,le_min hp.1 hp.2,?_⟩
  intro h
  split
  · rw [sub_self,mul_zero]
    exact mul_nonneg (by norm_num) (total_nonneg _ _ _ _)
  · rename_i hh
    rw [sub_zero,mul_one]
    exact hbad h (fun hx => hh ((footprint_iff ok ty C h).mp hx))

theorem mixed_deficit {Ω : Type} [Fintype Ω] {g M L : ℕ}
    (ok : H → A → Bool) (ty : H → A → Bool × I) (block : Bool × I → Finset H)
    (hg : 2≤g) (hi : Fintype.card I = g)
    (hc : ∀ a t,(footprint ok ty a t).card≤g)
    (hb : ∀ t,(block t).card≤2*g^2)
    (hw : ∀ a t,2<(footprint ok ty a t).card → footprint ok ty a t ⊆ block t)
    (e : Ω → H → Fin M) (a : Ω → Fin M → A) (w : Ω → Fin M → Bool → Fin L)
    (r : Ω → Fin L → Profile I ℝ)
    (p : Ω → ℝ) (hp : ∑ i,p i = 1) (hp' : ∀ i,0≤p i)
    (R : ℝ)
    (hr : ∀ h, ∑ i,p i * totalBill g (ok h (a i (e i h)))
       (ty h (a i (e i h))) (r i ∘ w i (e i h)) ≤ 4 * Fintype.card (Mask I) * R) :
    (Fintype.card H:ℝ)*(1-128*R) ≤
       (min (g*M) (2*M+2*g*(g-2)*min (2*g) (L/2)) : ℕ) := by
  choose G hG hfee using fun i =>
    deterministic_deficit ok ty block hg hi hc hb hw (e i) (a i) (w i) (r i)
  apply seed_coverage p G _ _ hp hp' (fun i => Nat.cast_le.mpr (hG i))
  intro h
  let I₀ := fun i => if h∈G i then (1:ℝ) else 0
  have hh := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hfee i h) (hp' i))
  have h₁ := missing_mass p I₀ (Fintype.card (Mask I)) hp
  unfold I₀ at h₁
  rw [← h₁] at hh
  have h₂ := hr h
  have h₃ : (0:ℝ)< Fintype.card (Mask I) := by positivity
  simp only [mul_ite,mul_one,mul_zero] at hh
  have hm : ∀ x y : ℝ,x * (32 * y) = 32 * (x*y) := by intros;ring
  simp only [hm,← Finset.mul_sum] at hh
  apply le_of_mul_le_mul_left _ h₃
  linarith only [hh,h₂]

end Deficit

end TypedEBQ
end
#print axioms TypedEBQ.label_table
#print axioms TypedEBQ.decoder_bound
#print axioms TypedEBQ.typed_cut_iff
#print axioms TypedEBQ.symbols_union
#print axioms TypedEBQ.missing_mass
#print axioms TypedEBQ.interchange
#print axioms TypedEBQ.common_design_lower
#print axioms TypedEBQ.common_design_upper
#print axioms TypedEBQ.seed_coverage
#print axioms TypedEBQ.scored_active
#print axioms TypedEBQ.scored_silent
#print axioms TypedEBQ.blank_cost
#print axioms TypedEBQ.no_cost
#print axioms TypedEBQ.zero_iff
#print axioms TypedEBQ.gap_nonneg
#print axioms TypedEBQ.cost_ceiling
#print axioms TypedEBQ.silent_ceiling
#print axioms TypedEBQ.pair_cost
#print axioms TypedEBQ.part_nonneg
#print axioms TypedEBQ.pair_part
#print axioms TypedEBQ.flip_inv
#print axioms TypedEBQ.detect
#print axioms TypedEBQ.oracle_injective
#print axioms TypedEBQ.score_nonneg
#print axioms TypedEBQ.separated
#print axioms TypedEBQ.charged_word
#print axioms TypedEBQ.charged_row
#print axioms TypedEBQ.flip_sign
#print axioms TypedEBQ.sign_prod
#print axioms TypedEBQ.odd_sum
#print axioms TypedEBQ.sign_sum
#print axioms TypedEBQ.sign_orthogonal
#print axioms TypedEBQ.coherent_zero
#print axioms TypedEBQ.coherent_proj
#print axioms TypedEBQ.coherent_square
#print axioms TypedEBQ.reverse_inv
#print axioms TypedEBQ.coherent_odd
#print axioms TypedEBQ.bsc_likelihood
#print axioms TypedEBQ.bsc_sum
#print axioms TypedEBQ.posterior_mean
#print axioms TypedEBQ.posterior_second
#print axioms TypedEBQ.blank_part_lower
#print axioms TypedEBQ.empty_table
#print axioms TypedEBQ.one_table_all_queries
#print axioms TypedEBQ.row_normalization
#print axioms TypedEBQ.count_union
#print axioms TypedEBQ.segment_arithmetic
#print axioms TypedEBQ.two_caps
#print axioms TypedEBQ.regular_iff
#print axioms TypedEBQ.active_tags
#print axioms TypedEBQ.charged_geometry
#print axioms TypedEBQ.frontier_equiv
#print axioms TypedEBQ.wide_floor
#print axioms TypedEBQ.coverage_identity
#print axioms TypedEBQ.envelope
#print axioms TypedEBQ.common_split
#print axioms TypedEBQ.tolerant_floor
#print axioms TypedEBQ.footprint_iff
#print axioms TypedEBQ.total_nonneg
#print axioms TypedEBQ.deterministic_deficit
#print axioms TypedEBQ.mixed_deficit
