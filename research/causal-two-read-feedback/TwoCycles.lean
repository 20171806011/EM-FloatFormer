import TwoDesks

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section RationalCuts

variable {x y : ℝ} {G E : Finset ℝ} {i j p : ℕ}

def rationalGrid (G : Finset ℝ) :=
  ∀ x∈G,∃ u : ℚ,(u:ℝ)=x

def finiteCycle (p : ℕ) (X : Finset ℝ) :=
  rationalGrid X ∧ ∀ x∈X,stripDigit x p∈X

theorem digit_combine (x : ℝ) (i j : ℕ) :
    stripDigit (stripDigit x i) j=stripDigit x (i+j) := by
  have he : (2:ℝ)^j*stripDigit x i=(2:ℝ)^(i+j)*x-
      (((2:ℤ)^j*⌊(2:ℝ)^i*x⌋):ℤ) := by
    rw [stripDigit,pow_add]
    push_cast
    ring
  rw [stripDigit,he,Int.floor_sub_intCast,stripDigit]
  push_cast
  ring

theorem digit_fraction (u : ℚ) (i : ℕ) :
    ∃ k : ℤ,0≤k ∧ k≤u.den ∧ (k:ℝ)/u.den=stripDigit (u:ℝ) i := by
  let k := (2:ℤ)^i*u.num-⌊(2:ℝ)^i*u⌋*u.den
  have hd : (0:ℝ)<u.den := by exact_mod_cast u.den_pos
  have he : (k:ℝ)/u.den=stripDigit (u:ℝ) i := by
    unfold k
    rw [stripDigit]
    push_cast
    rw [Rat.cast_def u]
    field_simp
  obtain ⟨hl,hr⟩ := digit_bounds (u:ℝ) i
  rw [←he] at hl hr
  have hh : (0:ℝ)≤k := by simpa using (le_div_iff₀ hd).mp hl
  exact ⟨k,by exact_mod_cast hh,
    by exact_mod_cast ((div_lt_one hd).mp hr).le,he⟩

theorem digit_finite (hx : ∃ u : ℚ,(u:ℝ)=x) :
    (Set.range (stripDigit x)).Finite := by
  obtain ⟨u,rfl⟩ := hx
  let S := (Finset.Icc 0 (u.den:ℤ)).image (fun k : ℤ => (k:ℝ)/u.den)
  refine S.finite_toSet.subset ?_
  rintro _ ⟨i,rfl⟩
  obtain ⟨k,hk,hk',he⟩ := digit_fraction u i
  exact Finset.mem_image.mpr ⟨k,Finset.mem_Icc.mpr ⟨hk,hk'⟩,he⟩

theorem digit_rational (hx : ∃ u : ℚ,(u:ℝ)=x) (i : ℕ) :
    ∃ u : ℚ,(u:ℝ)=stripDigit x i := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨k,_,_,he⟩ := digit_fraction u i
  exact ⟨(k:ℚ)/u.den,by push_cast;exact he⟩

theorem one_cycle (hx : ∃ u : ℚ,(u:ℝ)=x) (hl : 0≤x) (hr : x<1) :
    ∃ X : Finset ℝ,x∈X ∧ finiteCycle 1 X := by
  let X := (digit_finite hx).toFinset
  have hh : ∀ y,y∈X ↔ ∃ i,stripDigit x i=y := by
    intro y
    rw [show X=(digit_finite hx).toFinset from rfl,Set.Finite.mem_toFinset];rfl
  refine ⟨X,(hh _).mpr ⟨0,digit_zero hl hr⟩,?_,?_⟩
  · intro y hy
    obtain ⟨i,rfl⟩ := (hh _).mp hy
    exact digit_rational hx i
  intro y hy
  obtain ⟨i,rfl⟩ := (hh _).mp hy
  exact (hh _).mpr ⟨i+1,(digit_combine _ _ _).symm⟩

end RationalCuts

section RationalHull

variable {G E : Finset ℝ} {x : ℝ}

def sweepsDigits (G E : Finset ℝ) :=
  ∀ x∈G,∀ i : ℕ,stripDigit x i=0 ∨ stripDigit x i∈E

theorem single_hull (hx : ∃ u : ℚ,(u:ℝ)=x) :
    ∃ E : Finset ℝ,CutsIn E ∧ Forward E ∧ ∀ i,stripDigit x i=0 ∨ stripDigit x i∈E := by
  let S := (digit_finite hx).toFinset
  let E := S.erase 0
  have hh (y) : y∈E ↔ y≠0 ∧ ∃ i,stripDigit x i=y := by
    simp only [E,S,Finset.mem_erase,Set.Finite.mem_toFinset,Set.mem_range]
  have hu (i : ℕ) : stripDigit x i=0 ∨ stripDigit x i∈E := by
    by_cases he : stripDigit x i=0
    · exact Or.inl he
    exact Or.inr ((hh _).mpr ⟨he,i,rfl⟩)
  refine ⟨E,?_,?_,hu⟩
  · intro y hy
    obtain ⟨hp,i,rfl⟩ := (hh _).mp hy
    have hv := digit_bounds x i
    exact ⟨hv.1.lt_of_ne hp.symm,hv.2⟩
  intro y hy
  obtain ⟨_,i,rfl⟩ := (hh _).mp hy
  rw [strip_twice]
  exact hu _

theorem rational_hull (h : rationalGrid G) :
    ∃ E : Finset ℝ,CutsIn E ∧ Forward E ∧ sweepsDigits G E := by
  induction G using Finset.induction with
  | empty => exact ⟨∅,by simp [CutsIn],by simp [Forward],by simp [sweepsDigits]⟩
  | @insert x G _ ih =>
    obtain ⟨E,hE,hF,hh⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    obtain ⟨T,hT,hU,hu⟩ := single_hull (h x (Finset.mem_insert_self _ _))
    refine ⟨_,cuts_in_union hE hT,forward_union hF hU,?_⟩
    intro y hy i
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact (hu i).imp_right (Finset.mem_union_right _)
    exact (hh _ hy i).imp_right (Finset.mem_union_left _)

theorem rational_guards (h : rationalGrid G) (hg : CutsIn G) :
    ∃ E : Finset ℝ,CutsIn E ∧ Forward E ∧ G⊆E := by
  obtain ⟨E,hE,hF,hh⟩ := rational_hull h
  refine ⟨_,hE,hF,?_⟩
  intro x hx
  have hu := hg _ hx
  have hw := hh x hx 0
  rw [digit_zero hu.1.le hu.2] at hw
  exact hw.resolve_left hu.1.ne'

end RationalHull

section OrbitRay

variable {q H z p N : ℕ} {x : ℝ}

def raySnap (q H z : ℕ) := roundedGate (rayScale q z) (z/q+H)
def cycleSeed (x : ℝ) (q H z : ℕ) (s : Bool) := radPt x s (raySnap q H z)
def evenKeys (q p N : ℕ) := logKeys (fun _ => False) q p N

theorem ray_snap_error (hq : 0<q) (H z : ℕ) :
    (1-2*pix H)*rayScale q z≤raySnap q H z ∧ raySnap q H z≤(1+2*pix H)*rayScale q z := by
  have hh := rounded_distance (rayScale q z) (z/q+H)
  unfold raySnap
  constructor <;> linarith only [hh,ray_round hq z H,pix_pos (z/q+H)]

theorem ray_snap_shift (hq : 0<q) (H z p : ℕ) :
    2^p*raySnap q H (z+q*p)=raySnap q H z := by
  have hh : (z+q*p)/q+H=z/q+H+p := by
    rw [Nat.add_mul_div_left _ _ hq]
    omega
  have hw : (2:ℝ)^(z/q+H+p)*rayScale q (z+q*p)=(2:ℝ)^(z/q+H)*rayScale q z := by
    rw [pow_add,ray_add,ray_power hq,pix]
    field_simp
  rw [raySnap,raySnap,roundedGate,roundedGate,hh,hw,pow_add (2:ℝ) (z/q+H) p]
  field_simp

theorem point_shift (hq : 0<q) (x : ℝ) (H z p : ℕ) (s : Bool) :
    stripDigit (cycleSeed x q H (z+q*p) s) p=
      stripDigit (cycleSeed (stripDigit x p) q H z s) 0 := by
  have he : (2:ℝ)^p*cycleSeed x q H (z+q*p) s=
      cycleSeed (stripDigit x p) q H z s+⌊(2:ℝ)^p*x⌋ := by
    unfold cycleSeed radPt stripDigit
    rw [mul_add,mul_left_comm _ (sg s),ray_snap_shift hq]
    ring
  rw [stripDigit,he,Int.floor_add_intCast]
  simp only [stripDigit,pow_zero,one_mul]
  push_cast
  ring

theorem point_rational (hx : ∃ u : ℚ,(u:ℝ)=x) (q H z : ℕ) (s : Bool) :
    ∃ u : ℚ,(u:ℝ)=cycleSeed x q H z s := by
  obtain ⟨u,rfl⟩ := hx
  let l:=z/q+H
  let k:=⌊(2:ℝ)^l*rayScale q z⌋
  have hh : raySnap q H z=(k:ℝ)/2^l := rfl
  refine ⟨u+(if s then (1:ℚ) else -1)*((k:ℚ)/2^l),?_⟩
  rw [cycleSeed,radPt,hh]
  cases s <;> simp [sg]

theorem even_key (hz : z∈evenKeys q p N)
    (hl : q*p≤z) : ∃ w∈evenKeys q p N,z=w+q*p := by
  have hm : z<q*N ∧ p ∣ z := by
    simpa [mem_logKeys,logPick,logRoot,constant_origin,evenKeys] using hz
  refine ⟨z-q*p,?_,by omega⟩
  have hw : p ∣ z-q*p := Nat.dvd_sub hm.2 (dvd_mul_left _ _)
  have hu : z-q*p<q*N := (Nat.sub_le _ _).trans_lt hm.1
  simpa [mem_logKeys,logPick,logRoot,constant_origin,evenKeys] using And.intro hu hw

end OrbitRay

section CycleAtlas

variable {q p N H z i : ℕ} {X : Finset ℝ} {x : ℝ} {s : Bool}

def startsAt (X : Finset ℝ) (q H : ℕ) (Z : Finset ℕ) :=
  ((X ×ˢ Z) ×ˢ (Finset.univ : Finset Bool)).image fun u =>
    cycleSeed u.1.1 q H u.1.2 u.2

def tracks (X : Finset ℝ) (q p H N : ℕ) :=
  ((startsAt X q H (evenKeys q p N)) ×ˢ (Finset.range p)).image fun u =>
    stripDigit u.1 u.2

def atlas (X : Finset ℝ) (q p H N : ℕ) := (tracks X q p H N).erase 0

theorem start_iff {Z : Finset ℕ} {y : ℝ} :
    y∈startsAt X q H Z ↔ ∃ x∈X,∃ z∈Z,∃ s,cycleSeed x q H z s=y := by
  constructor
  · intro h
    obtain ⟨⟨⟨x,z⟩,s⟩,hm,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp (Finset.mem_product.mp hm).1
    exact ⟨_,hl,_,hr,s,rfl⟩
  rintro ⟨x,hx,z,hz,s,rfl⟩
  exact Finset.mem_image.mpr ⟨((x,z),s),Finset.mem_product.mpr
    ⟨Finset.mem_product.mpr ⟨hx,hz⟩,Finset.mem_univ _⟩,rfl⟩

theorem starts_rational (hX : rationalGrid X) (q H : ℕ) (Z : Finset ℕ) :
    rationalGrid (startsAt X q H Z) := by
  intro y hy
  obtain ⟨x,hx,z,_,s,rfl⟩ := start_iff.mp hy
  exact point_rational (hX x hx) q H z s

theorem in_tracks {y : ℝ} : y∈tracks X q p H N ↔
    ∃ x∈X,∃ z∈evenKeys q p N,∃ s,∃ i<p,stripDigit (cycleSeed x q H z s) i=y := by
  constructor
  · intro h
    obtain ⟨⟨u,i⟩,hm,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp hm
    obtain ⟨x,hx,z,hz,s,rfl⟩ := start_iff.mp hl
    exact ⟨_,hx,_,hz,s,_,Finset.mem_range.mp hr,rfl⟩
  rintro ⟨x,hx,z,hz,s,i,hi,rfl⟩
  exact Finset.mem_image.mpr ⟨(_,i),Finset.mem_product.mpr
    ⟨start_iff.mpr ⟨_,hx,_,hz,s,rfl⟩,Finset.mem_range.mpr hi⟩,rfl⟩

theorem atlas_in (X : Finset ℝ) (q p H N : ℕ) : CutsIn (atlas X q p H N) := by
  intro y hy
  obtain ⟨hp,h⟩ := Finset.mem_erase.mp hy
  obtain ⟨x,_,z,_,s,i,_,rfl⟩ := in_tracks.mp h
  have hu := digit_bounds (cycleSeed x q H z s) i
  exact ⟨hu.1.lt_of_ne hp.symm,hu.2⟩

theorem atlas_count (X : Finset ℝ) (hq : 0<q) (p H N : ℕ) :
    (atlas X q p H N).card≤2*X.card*(q*N+p) := by
  have ht : (tracks X q p H N).card≤(startsAt X q H (evenKeys q p N)).card*p := by
    simpa only [Finset.card_product,Finset.card_range] using
      (show (tracks X q p H N).card≤((startsAt X q H (evenKeys q p N)) ×ˢ (Finset.range p)).card
        from Finset.card_image_le)
  have hs : (startsAt X q H (evenKeys q p N)).card≤X.card*(evenKeys q p N).card*2 := by
    simpa only [Finset.card_product,Finset.card_univ,Fintype.card_bool] using
      (show (startsAt X q H (evenKeys q p N)).card≤
        ((X ×ˢ (evenKeys q p N)) ×ˢ (Finset.univ : Finset Bool)).card from Finset.card_image_le)
  refine Finset.card_erase_le.trans (ht.trans ((Nat.mul_le_mul_right p hs).trans ?_))
  unfold evenKeys
  nlinarith only [Nat.mul_le_mul_left (2*X.card) (regular_price hq p N)]

end CycleAtlas

section CycleCover

variable {q p N H z i : ℕ} {X E : Finset ℝ} {x A h R : ℝ}

theorem next_track (hX : finiteCycle p X) (hq : 0<q)
    (he : sweepsDigits (startsAt X q H (Finset.range (q*p))) E)
    (hy : x∈tracks X q p H N) :
    twice x=0 ∨ twice x∈tracks X q p H N ∨ twice x∈E := by
  obtain ⟨y,hx,z,hz,s,j,hj,rfl⟩ := in_tracks.mp hy
  rw [strip_twice]
  by_cases hn : j+1<p
  · exact Or.inr (Or.inl (in_tracks.mpr ⟨_,hx,_,hz,s,_,hn,rfl⟩))
  rw [show j+1=p by omega]
  by_cases hu : z<q*p
  · exact (he _ (start_iff.mpr ⟨_,hx,_,Finset.mem_range.mpr hu,s,rfl⟩) p).imp_right Or.inr
  obtain ⟨w,hw,rfl⟩ := even_key hz (le_of_not_gt hu)
  rw [point_shift hq]
  exact Or.inr (Or.inl (in_tracks.mpr ⟨_,hX.2 _ hx,_,hw,s,0,by omega,rfl⟩))

theorem atlas_forward (hX : finiteCycle p X) (hq : 0<q)
    (he : sweepsDigits (startsAt X q H (Finset.range (q*p))) E) (hf : Forward E)
    (N : ℕ) : Forward (atlas X q p H N∪E) := by
  intro x hx
  rcases Finset.mem_union.mp hx with h|h
  · have hh := next_track hX hq he (N:=N) (Finset.mem_erase.mp h).2
    rcases hh with h₀|h₀|h₀
    · exact Or.inl h₀
    · by_cases hn : twice x=0
      · exact Or.inl hn
      exact Or.inr (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hn,h₀⟩))
    exact Or.inr (Finset.mem_union_right _ h₀)
  exact (hf _ h).imp_right (Finset.mem_union_right _)

theorem cycle_cover (hX : finiteCycle p X) (hx : x∈X)
    (hA : 0<A) (hh : h≤1/2) (hl : h≤x) (hr : h≤1-x)
    (hq : 0<q) (hp : 0<p) (hg : radBase q^p<R) :
    ∃ K : ℕ,∀ N : ℕ,∃ E : Finset ℝ,CutsIn E ∧ Forward E ∧
      RingHits E x R (A*pix N) h ∧ E.card≤2*X.card*q*N+K := by
  obtain ⟨H,_,h₀,h₁⟩ := ray_precision hg
  obtain ⟨D,hD⟩ := pick_depth hA
  obtain ⟨E,hE,hF,he⟩ := rational_hull
    (starts_rational hX.1 q H (Finset.range (q*p)))
  refine ⟨2*X.card*(q*D+p)+E.card,?_⟩
  intro N
  let U := atlas X q p H (N+D)
  refine ⟨_,cuts_in_union (atlas_in _ _ _ _ _) hE,atlas_forward hX hq he hF (N+D),?_,?_⟩
  · apply join_rings
    intro s u v hu hw hv hk
    obtain ⟨z,hz,hz₀,hz₁⟩ := ray_window (M:=fun _ => False) hq hp
      (mul_pos (by norm_num : (0:ℝ)<2) (pix_pos H)).le h₀ h₁ hD.le hw (hv.trans hh) hk
    have h₂ := hz₀.trans_le (ray_snap_error hq H z).1
    have h₃ := (ray_snap_error hq H z).2.trans_lt hz₁
    have hj := rad_inside hl hr (hu.trans h₂) (h₃.trans_le hv) s
    refine ⟨_,⟨h₂,h₃⟩,Finset.mem_erase.mpr ⟨hj.1.ne',?_⟩⟩
    exact in_tracks.mpr ⟨_,hx,_,hz,s,0,hp,digit_zero hj.1.le hj.2⟩
  refine (Finset.card_union_le U E).trans ?_
  unfold U
  nlinarith only [atlas_count X hq p H (N+D)]

end CycleCover

section FiniteGuards

variable {P : Model} {d : Profile} {n : ℕ} {t r x : ℝ}

theorem one_rational (hx : ∃ u : ℚ,(u:ℝ)=P.c) (b : Bool) :
    rationalGrid (inUnit (breakGates P b 1)) := by
  intro x h
  obtain ⟨y,hy,hx'⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp h).1
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
  have he : bottom b 1 i= -1 ∨ bottom b 1 i=1 := by
    have hh := Finset.mem_range.mp hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact Or.inl (start_bottom _ _)
    exact Or.inr ((tile_meet _ _ 0).symm.trans (end_top _ (by decide) rfl))
  rcases he with he|he
  · rw [he] at hx'
    have hs : (1-(-1))*P.c^2/2=P.c^2 := by ring
    simp only [preimages,hs,Real.sqrt_sq (pivot_pos P).le,Finset.mem_insert,
      Finset.mem_singleton,sub_self] at hx'
    obtain ⟨u,hu⟩ := hx
    rcases hx' with rfl|rfl
    · exact ⟨u+u,by simp only [Rat.cast_add,hu]⟩
    exact ⟨0,by simp⟩
  rw [he] at hx'
  have hh : x=P.c := by simpa [preimages] using hx'
  exact hh.symm ▸ hx

theorem finite_guards (P : Model) (d : Profile) (n : ℕ) (hr : 0<r)
    (hG : rationalGrid (inUnit (breakGates P d.both n))) :
    ∃ E : Finset ℝ,guardSet P d n r E ∧ Forward E := by
  obtain ⟨S,hS,hF,hs⟩ := rational_guards hG (inside_filter _)
  obtain ⟨G,hg⟩ := guard_exists P d n (half_pos hr)
  obtain ⟨j,hj⟩ := pick_depth (half_pos (half_pos hr))
  let E := S∪gateCloud G j
  refine ⟨E,⟨cuts_in_union hS (cloud_inside _ _),?_⟩,forward_union hF (cloud_forward _ _)⟩
  intro x y hx hy h
  have hc := inside_solid (G:=breakGates P d.both n) hx.1 hy.2
    (fun z hz => h z (Finset.mem_union_left _ (hs hz)))
  refine ⟨?_,hc⟩
  have ha : unitPt (min y (x+pix j)) :=
    ⟨le_min hy.1 (add_nonneg hx.1 (pix_pos _).le),(min_le_left _ _).trans hy.2⟩
  have hh := shifted_guard hx.1 h (join_approx _ (cloud_approx hg.1 j))
  have hu := (hg.2 _ _ ha hy hh).1
  linarith only [hu,hj,min_le_right y (x+pix j)]

theorem ready_assembly (hn : 0<n) (ht : 0<t) (hu : t<pivotSlope P d n)
    (hG : rationalGrid (inUnit (breakGates P d.both n))) :
    ∃ W : Assembly P d n t,Forward W.G := by
  obtain ⟨W⟩ := prepare_assembly hn ht hu
  have hr : 0<W.r := by linarith only [W.small,pix_pos W.D]
  obtain ⟨E,hE,hF⟩ := finite_guards P d n hr hG
  exact ⟨{W with G:=E,guard:=hE},hF⟩

end FiniteGuards

section CycleUpper

variable {P : Model} {d : Profile} {s : Bool} {q p n k : ℕ} {t : ℝ} {X : Finset ℝ}

def repeats (P : Model) (p : ℕ) := 0<p ∧ stripDigit P.c p=P.c
def minimalPeriod (P : Model) (p : ℕ) :=
  repeats P p ∧ ∀ i j,i<j → j<p → stripDigit P.c i≠stripDigit P.c j

theorem cycle_rational (h : repeats P p) : ∃ u : ℚ,(u:ℝ)=P.c :=
  same_tail_rational h.1 ((digit_zero (pivot_pos P).le P.right).trans h.2.symm)

theorem cycle_length (h : repeats P p) : 2≤p := by
  have hp := h.1
  by_contra! hu
  have hh := h.2
  rw [show p=0+1 by omega,←strip_twice,digit_zero (pivot_pos P).le P.right] at hh
  rw [twice,ite_eq_right (not_lt.mpr P.left)] at hh
  linarith only [hh,P.right]

theorem singleton_cycle (h : repeats P p) : finiteCycle p {P.c} := by
  constructor
  · intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact cycle_rational h
  intro x hx
  rw [Finset.mem_singleton.mp hx,h.2]
  exact Finset.mem_singleton_self _

theorem cycle_size (hQ : tightTier s d k n)
    (hX : finiteCycle p X) (hx : P.c∈X)
    (hq : 0<q) (hp : 0<p) (hg : radBase q^p<pivotRatio (pivotSlope P d n))
    (hG : rationalGrid (inUnit (breakGates P d.both n))) :
    ∃ J : ℕ,∀ N : ℕ,leastNames true s P d k n N≤copies s (2*X.card*q*N)+J := by
  obtain ⟨hl,hu⟩ := pivot_range P d hQ.1
  obtain ⟨t,ht,ht',hg'⟩ := ratio_decrease hl (by linarith only [hu])
    (pow_pos (base_pos q) p) hg
  obtain ⟨W,hW⟩ := ready_assembly hQ.1 ht ht' hG
  have hw := W.center.2.1
  obtain ⟨K,hK⟩ := cycle_cover hX hx (throat_pos P d ht W.high)
    (h:=W.h) (by linarith only [P.left,hw]) (by linarith only [P.left,hw]) hw hq hp hg'
  refine ⟨2*(K+W.G.card+1),?_⟩
  intro N
  obtain ⟨E,hE,hF,he,hc⟩ := hK N
  have hj := cuts_in_union hE W.guard.1
  have hh := assembly_covers W (join_rings W.G he) (join_approx _ (exact_approx W.G _))
  refine (least_le (desk_cost (online:=true) hj (fun _ => forward_union hF hW)
    hh hQ.2.1)).trans ?_
  rw [cell_count hj]
  have hi := Finset.card_union_le E W.G
  unfold copies
  split <;> omega

theorem cycle_upper_one (hQ : tightTier s d k 1) (h : repeats P p)
    (hq : 0<q) (hg : radBase q^p<pivotRatio (pivotSlope P d 1)) :
    ∃ J : ℕ,∀ N : ℕ,leastNames true s P d k 1 N≤copies s (2*q*N)+J := by
  simpa using cycle_size hQ (singleton_cycle h) (Finset.mem_singleton_self _)
    hq h.1 hg (one_rational (cycle_rational h) d.both)

theorem rational_linear (hQ : tightTier s d k n) (hx : ∃ u : ℚ,(u:ℝ)=P.c) :
    ∃ J : ℕ,∀ N : ℕ,leastNames true s P d k n N≤J*(N+1) := by
  obtain ⟨X,hc,hX⟩ := one_cycle hx (pivot_pos P).le P.right
  have hl := (pivot_range P d hQ.1).1
  obtain ⟨W⟩ := prepare_assembly hQ.1 (half_pos hl) (half_lt_self hl)
  obtain ⟨q,hq,hg⟩ := mild_grid W.low W.high
  have hw := W.center.2.1
  obtain ⟨K,hK⟩ := cycle_cover hX hc (throat_pos P d W.low W.high)
    (h:=W.h) (by linarith only [P.left,hw]) (by linarith only [P.left,hw]) hw hq
    (by decide : 0<1) hg
  refine ⟨2*(2*X.card*q+K+W.G.card*(W.D+2)+1),?_⟩
  intro N
  obtain ⟨E,hE,hF,he,hK'⟩ := hK N
  let j:=W.D+(N+N)
  let U:=gateCloud W.G j
  have hj := cuts_in_union hE (cloud_inside W.G j)
  have hh := assembly_covers W (join_rings U he) (join_approx _ (cloud_approx W.guard.1 j))
  refine (least_le (desk_cost (online:=true) hj (fun _ => forward_union hF (cloud_forward _ _))
    hh hQ.2.1)).trans ?_
  rw [cell_count hj]
  have hf : (E∪U).card≤2*X.card*q*N+K+W.G.card*(W.D+(N+N)) :=
    (Finset.card_union_le E U).trans (Nat.add_le_add hK' (cloud_bound _ _))
  have hu : ∀ a b : ℕ,a≤b → copies s a≤2*b := by
    intro a b h
    unfold copies
    split <;> omega
  rw [Nat.mul_assoc]
  apply hu
  nlinarith only [hf,Nat.zero_le (X.card*q),Nat.zero_le (K*N),
    Nat.zero_le (W.G.card*W.D*N),Nat.zero_le W.G.card,Nat.zero_le N]

end CycleUpper

end Feedback

#print axioms Feedback.digit_combine
#print axioms Feedback.digit_fraction
#print axioms Feedback.digit_finite
#print axioms Feedback.digit_rational
#print axioms Feedback.one_cycle
#print axioms Feedback.single_hull
#print axioms Feedback.rational_hull
#print axioms Feedback.rational_guards
#print axioms Feedback.ray_snap_error
#print axioms Feedback.ray_snap_shift
#print axioms Feedback.point_shift
#print axioms Feedback.point_rational
#print axioms Feedback.even_key
#print axioms Feedback.start_iff
#print axioms Feedback.starts_rational
#print axioms Feedback.in_tracks
#print axioms Feedback.atlas_in
#print axioms Feedback.atlas_count
#print axioms Feedback.next_track
#print axioms Feedback.atlas_forward
#print axioms Feedback.cycle_cover
#print axioms Feedback.one_rational
#print axioms Feedback.finite_guards
#print axioms Feedback.ready_assembly
#print axioms Feedback.cycle_rational
#print axioms Feedback.cycle_length
#print axioms Feedback.singleton_cycle
#print axioms Feedback.cycle_size
#print axioms Feedback.cycle_upper_one
#print axioms Feedback.rational_linear
