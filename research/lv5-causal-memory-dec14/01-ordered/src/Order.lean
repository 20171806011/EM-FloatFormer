import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

/-! A finite ordered collection of interval rows can be normalized with
no new labels, then made coordinatewise monotone with no new mode values. -/
noncomputable section
namespace OrderedModes

theorem between_valid {X B : Type} [LinearOrder X] [LinearOrder B]
    {lo hi : X → B} (hl : Monotone lo) (hh : Monotone hi)
    {x y z : X} (hxy : x ≤ y) (hyz : y ≤ z) {b : B}
    (hx : b ≤ hi x) (hz : lo z ≤ b) : lo y ≤ b ∧ b ≤ hi y :=
  ⟨(hl hyz).trans hz,hx.trans (hh hxy)⟩

theorem contiguous_select {X Q : Type} [LinearOrder X] [LinearOrder Q] [Fintype Q]
    (l r : Q → X) (hr : Monotone r)
    (covers : ∀ x, ∃ q, l q ≤ x ∧ x ≤ r q) :
    ∃ p : X → Q, Monotone p ∧ ∀ x, l (p x) ≤ x ∧ x ≤ r (p x) := by
  classical
  let available (x : X) : Finset Q := Finset.univ.filter (fun q => l q ≤ x)
  have av (x q) : q ∈ available x ↔ l q ≤ x := by simp [available]
  have hn (x) : (available x).Nonempty := by
    obtain ⟨q,hq,_⟩ := covers x
    exact ⟨q,(av x q).mpr hq⟩
  let p (x : X) := (available x).max' (hn x)
  have hp (x) : p x ∈ available x := Finset.max'_mem (available x) (hn x)
  have top (x q) (h : l q ≤ x) : q ≤ p x := (available x).le_max' q ((av x q).mpr h)
  refine ⟨p,?_,?_⟩
  · intro x y hxy
    exact top y (p x) (((av x (p x)).mp (hp x)).trans hxy)
  intro x
  obtain ⟨q,hq,hx⟩ := covers x
  exact ⟨(av x (p x)).mp (hp x),hx.trans (hr (top x q hq))⟩

theorem prefix_modes {X Q B : Type} [LinearOrder X] [LinearOrder Q] [LinearOrder B] [Fintype Q]
    (p : X → Q) (hp : Monotone p)
    (b : Q → B) (lo hi : X → B) (hh : Monotone hi)
    (valid : ∀ x, lo x ≤ b (p x) ∧ b (p x) ≤ hi x) :
    ∃ v : X → B, Monotone v ∧ (∀ x, lo x ≤ v x ∧ v x ≤ hi x) ∧
      (∀ x, ∃ q, b q=v x) ∧ (∀ x y, p x=p y → v x=v y) := by
  classical
  let S (q : Q) := Finset.univ.filter (fun k : Q => k ≤ q ∧ ∃ x, p x=k)
  have ms (q k) : k ∈ S q ↔ k ≤ q ∧ ∃ x, p x=k := by simp [S]
  have hp' (x) : p x ∈ S (p x) := (ms _ _).mpr ⟨le_rfl,⟨x,rfl⟩⟩
  let T (q : Q) := (S q).image b
  have hb (x) : b (p x) ∈ T (p x) := Finset.mem_image.mpr ⟨p x,hp' x,rfl⟩
  have hN (x) : (T (p x)).Nonempty := ⟨b (p x),hb x⟩
  let v (x : X) := (T (p x)).max' (hN x)
  have hv (x) : v x ∈ T (p x) := Finset.max'_mem _ _
  have ht (x q) (h : b q ∈ T (p x)) : b q ≤ v x := (T (p x)).le_max' (b q) h
  refine ⟨v,?_,?_,?_,?_⟩
  · intro x y hxy
    obtain ⟨q,hq,hbq⟩ := Finset.mem_image.mp (hv x)
    rw [←hbq]
    exact ht y q (Finset.mem_image.mpr
      ⟨q,(ms _ _).mpr ⟨((ms _ _).mp hq).1.trans (hp hxy),((ms _ _).mp hq).2⟩,rfl⟩)
  · intro x
    constructor
    · exact (valid x).1.trans (ht x (p x) (hb x))
    obtain ⟨q,hq,hbq⟩ := Finset.mem_image.mp (hv x)
    rw [←hbq]
    by_cases he : q=p x
    · simpa [he] using (valid x).2
    obtain ⟨hqx,y,hy⟩ := (ms _ _).mp hq
    have hlt := lt_of_le_of_ne hqx he
    have hyx : y ≤ x := by
      by_contra! hx
      have h := hp (le_of_lt hx)
      rw [hy] at h
      exact (not_le_of_gt hlt) h
    exact ((by simpa [hy] using (valid y).2 : b q ≤ hi y)).trans (hh hyx)
  · intro x
    obtain ⟨q,_,hq⟩ := Finset.mem_image.mp (hv x)
    exact ⟨q,hq⟩
  intro x y h
  unfold v
  simp only [h]

theorem solo_tables {X Q B C : Type}
    [LinearOrder X] [LinearOrder Q] [LinearOrder B] [LinearOrder C] [Fintype Q]
    (p : X → Q) (hp : Monotone p)
    (b : Q → B) (c : Q → C)
    (lo hi : X → B) (lo' hi' : X → C) (hh : Monotone hi) (hh' : Monotone hi')
    (vb : ∀ x, lo x ≤ b (p x) ∧ b (p x) ≤ hi x)
    (vc : ∀ x, lo' x ≤ c (p x) ∧ c (p x) ≤ hi' x) :
    ∃ (v : X → B) (w : X → C), Monotone v ∧ Monotone w ∧
      (∀ x, lo x ≤ v x ∧ v x ≤ hi x ∧ lo' x ≤ w x ∧ w x ≤ hi' x) ∧
      (∀ x, (∃ q, b q = v x) ∧ (∃ q, c q = w x)) ∧
      (∀ x y, p x = p y → v x=v y ∧ w x=w y) := by
  obtain ⟨v,hv,hb,hr,hp'⟩ := prefix_modes p hp b lo hi hh vb
  obtain ⟨w,hw,hc,hs,hp''⟩ := prefix_modes p hp c lo' hi' hh' vc
  exact ⟨v,w,hv,hw,fun x => ⟨(hb x).1,(hb x).2,(hc x).1,(hc x).2⟩,
    fun x => ⟨hr x,hs x⟩,fun x y h => ⟨hp' x y h,hp'' x y h⟩⟩

end OrderedModes
