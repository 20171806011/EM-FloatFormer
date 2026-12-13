import TwoSingleSeam

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section ShortGrid

variable {J : Type} [Fintype J]
variable {f : ℝ → ℝ} {x y t σ δ : ℝ} {G : Finset ℝ} {same : Bool}
variable {L R c d C p q : ℝ}
variable {z Q : ℕ → ℝ} {I : Type} {b : I → Bool}
variable {M K U : Type} [Fintype M] [Fintype K] [Fintype U]
variable {H : Type} [Fintype H] {W : Action → Fog J H} {online : Bool} {n m : ℕ}
variable {r a h D P : ℝ} {A : Chart (Cell G) K} {hg : CutsIn G}

def soloGrid (n : ℕ) := lattice (2^n) ∪ wallGrid n

theorem solo_inside (n : ℕ) : CutsIn (soloGrid n) :=
  cuts_in_union (lattice_in _) (wall_grid_in _)

theorem solo_required (hg : CutsIn G) (hd : routeDomain true G (n+1)) : G⊆soloGrid n := by
  intro x hx
  by_cases he : stripDigit x n=0
  · apply Finset.mem_union_left
    refine scaled_member (by positivity) (hg _ hx) ⟨⌊(2:ℝ)^n*x⌋,?_⟩
    unfold stripDigit at he
    push_cast
    exact sub_eq_zero.mp he
  have hh (i : Fin (n+1)) : stripDigit x i.val∈G := by
    apply (Finset.mem_insert.mp (wall_orbit hg (hd.2 rfl) hx i.val)).resolve_left
    intro h
    exact he (by
      have ha := trail_zero h (n-i.val)
      rwa [Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)] at ha)
  let g (i : Fin (n+1)) : ↥G := ⟨_,hh i⟩
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt g
    (by rw [Fintype.card_coe,Fintype.card_fin];exact hd.1)
  have hu : stripDigit x i.val=stripDigit x j.val := congrArg Subtype.val he
  apply Finset.mem_union_right
  rcases lt_or_gt_of_ne hne with hh|hh
  · exact wall_from_repeat (hg _ hx) hh (Nat.le_of_lt_succ j.isLt) hu
  exact wall_from_repeat (hg _ hx) hh (Nat.le_of_lt_succ i.isLt) hu.symm

theorem periodic_lattice {i k : ℕ} (hi : i<k) (hx : x∈lattice (2^k-2^i)) :
    stripDigit x k=stripDigit x i := by
  obtain ⟨z,hz⟩ := lattice_scaled hx
  rw [Nat.cast_sub (pow_le_pow_right₀ (by norm_num) hi.le)] at hz
  push_cast at hz
  have hh : (2:ℝ)^k*x=2^i*x+z := by linarith only [hz]
  unfold stripDigit
  rw [hh,Int.floor_add_intCast]
  push_cast
  ring

theorem grid_lag (hx : x∈soloGrid n) :
    ∃ k≤n,stripDigit x k=0 ∨ ∃ i<k,stripDigit x k=stripDigit x i := by
  rcases Finset.mem_union.mp hx with he|he
  · obtain ⟨z,hz⟩ := lattice_scaled he
    push_cast at hz
    exact ⟨n,le_rfl,Or.inl (by simp [stripDigit,hz])⟩
  obtain ⟨k,hk,hh⟩ := Finset.mem_biUnion.mp he
  obtain ⟨i,hi,ht⟩ := Finset.mem_biUnion.mp hh
  exact ⟨k,Nat.le_of_lt_succ (Finset.mem_range.mp hk),
    Or.inr ⟨i,Finset.mem_range.mp hi,periodic_lattice (Finset.mem_range.mp hi) ht⟩⟩

end ShortGrid

section ShortOracle

variable {J : Type} [Fintype J]
variable {f : ℝ → ℝ} {x y t σ δ : ℝ} {G : Finset ℝ} {same : Bool}
variable {L R c d C p q : ℝ}
variable {z Q : ℕ → ℝ} {I : Type} {b : I → Bool}
variable {M K U : Type} [Fintype M] [Fintype K] [Fintype U]
variable {H : Type} [Fintype H] {W : Action → Fog J H} {online : Bool} {n m : ℕ}
variable {r a h D P : ℝ} {A : Chart (Cell G) K} {hg : CutsIn G}

theorem short_produce (hx : x∈soloGrid n) :
    ∃ G,CutsIn G ∧ routeDomain true G (n+1) ∧ x∈G := by
  have hu := solo_inside _ _ hx
  obtain ⟨k,hk,he⟩ := grid_lag hx
  have hp : 0<k := by
    by_contra! ht
    rw [Nat.eq_zero_of_le_zero ht,digit_zero hu.1.le hu.2] at he
    obtain ⟨i,hi,_⟩ := he.resolve_left hu.1.ne'
    omega
  let G := ((Finset.range k).image (stripDigit x)).erase 0
  have hm (i : ℕ) (hi : i<k) : stripDigit x i=0 ∨ stripDigit x i∈G := by
    by_cases hh : stripDigit x i=0
    · exact Or.inl hh
    exact Or.inr (Finset.mem_erase.mpr ⟨hh,Finset.mem_image.mpr
      ⟨i,Finset.mem_range.mpr hi,rfl⟩⟩)
  have hh : G.card≤n :=
    Finset.card_erase_le.trans (Finset.card_image_le.trans ((Finset.card_range k).trans_le hk))
  refine ⟨G,?_,⟨Nat.succ_le_succ hh,fun _ => ?_⟩,?_⟩
  · intro y hy
    obtain ⟨hn,hy⟩ := Finset.mem_erase.mp hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    have hs := digit_bounds x i
    exact ⟨lt_of_le_of_ne hs.1 hn.symm,hs.2⟩
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hy).2
    rw [strip_twice]
    rcases (show i+1≤k from Finset.mem_range.mp hi).eq_or_lt with hi|hi
    · rw [hi]
      rcases he with h|⟨j,hj,h⟩
      · exact Or.inl h
      rw [h]
      exact hm j hj
    exact hm _ hi
  have hs := hm 0 hp
  rw [digit_zero hu.1.le hu.2] at hs
  exact hs.resolve_left hu.1.ne'

theorem short_key (f : ℝ → ℝ) (n : ℕ) (C : ℝ) :
    singleKey true f (n+1) C ↔ ∃ x,Listed (soloGrid n) x ∧ warpCost |ripple (unitLine f x)|≤C := by
  constructor
  · rintro ⟨G,hg,hr,x,hx,he⟩
    exact ⟨x,hx.imp_right (Or.imp_right (fun h => solo_required hg hr h)),he⟩
  rintro ⟨x,hx,he⟩
  by_cases h : x∈soloGrid n
  · obtain ⟨G,hg,hr,hy⟩ := short_produce h
    exact ⟨G,hg,hr,x,Or.inr (Or.inr hy),he⟩
  exact ⟨∅,by simp [CutsIn],⟨by simp,fun _ => by simp [Forward]⟩,x,
    hx.imp_right (Or.imp_right (fun h' => (h h').elim)),he⟩

theorem short_oracle (hw : linearAxis W f) (hb : Function.Surjective b)
    (hm : Fintype.card M=n+1) (hk : Fintype.card K=3) (hu : 6≤Fintype.card U) :
    fogFits true (W ∘ axisAt b) M K U (dialPrice f C) ↔
      ∃ x,Listed (soloGrid n) x ∧ warpCost |ripple (unitLine f x)|≤C := by
  rw [single_oracle hw hb hk hu,hm,short_key]

end ShortOracle

section WarpRate

variable {J : Type} [Fintype J]
variable {f : ℝ → ℝ} {x y t σ δ : ℝ} {G : Finset ℝ} {same : Bool}
variable {L R c d C p q : ℝ}
variable {z Q : ℕ → ℝ} {I : Type} {b : I → Bool}
variable {M K U : Type} [Fintype M] [Fintype K] [Fintype U]
variable {H : Type} [Fintype H] {W : Action → Fog J H} {online : Bool} {n m : ℕ}
variable {r a h D P : ℝ} {A : Chart (Cell G) K} {hg : CutsIn G}

theorem warp_growth (hd : unitPt d) :
    1/2+d^2/4≤warpCost d ∧ warpCost d≤1/2+d^2/2 := by
  obtain ⟨h₁,h₂,h₃⟩ := warp_limits hd
  unfold warpCost
  refine ⟨?_,by linarith only [mul_nonneg h₁ (show 0≤1-d-warpShift d by
    linarith only [h₁,h₃])]⟩
  rcases le_total (warpRoot d) ((1-d)/2) with hh|hh
  · have he : (d+warpShift d)^2=4*warpShift d := by
      rw [warpShift,min_eq_left hh]
      exact warp_square hd
    linarith only [he,sq_nonneg (warpShift d),mul_nonneg hd.1 h₁]
  have hb := warp_balance hd
  have hv : 1/2≤d := by
    have hu := pow_le_pow_left₀ (add_nonneg hd.1 h₁) (add_le_add_right h₂ d) 2
    rw [warpShift,min_eq_right hh] at hb hu
    by_contra! he
    nlinarith only [hb,hu,he,hd.1]
  rw [warpShift,min_eq_right hh]
  linarith only [hv]

theorem warp_nearest (f : ℝ → ℝ) (n : ℕ) :
    ∃ x,Listed (soloGrid n) x ∧ ∀ y,Listed (soloGrid n) y →
      |ripple (f x)|≤ |ripple (f y)| := by
  let G := insert 0 (insert 1 (soloGrid n))
  have hh : G.Nonempty := ⟨0,Finset.mem_insert_self _ _⟩
  have hL (x : ℝ) : x∈G ↔ Listed (soloGrid n) x := by simp [G,Listed]
  obtain ⟨x,hx,he⟩ := Finset.exists_min_image G (fun x => |ripple (f x)|) hh
  exact ⟨x,(hL x).mp hx,fun y hy => he y ((hL y).mpr hy)⟩

theorem single_value (hw : linearAxis W f) (hb : Function.Surjective b)
    (hm : Fintype.card M=n+1) (hk : Fintype.card K=3) (hu : 6≤Fintype.card U)
    (hx : Listed (soloGrid n) x)
    (h : ∀ y,Listed (soloGrid n) y → |ripple (unitLine f x)|≤ |ripple (unitLine f y)|) :
    fogFits true (W ∘ axisAt b) M K U (dialPrice f C) ↔ warpCost |ripple (unitLine f x)|≤C := by
  have hh (z : ℝ) (hz : Listed (soloGrid n) z) :=
    warp_domain (unitLine_dial hw) (listed_unit (solo_inside _) hz)
  rw [short_oracle hw hb hm hk hu]
  exact ⟨fun ⟨y,hy,he⟩ => (warp_mono (hh x hx) (hh y hy) (h y hy)).trans he,
    fun he => ⟨x,hx,he⟩⟩

end WarpRate

end Feedback

#print axioms Feedback.solo_inside
#print axioms Feedback.solo_required
#print axioms Feedback.periodic_lattice
#print axioms Feedback.grid_lag
#print axioms Feedback.short_produce
#print axioms Feedback.short_key
#print axioms Feedback.short_oracle
#print axioms Feedback.warp_growth
#print axioms Feedback.warp_nearest
#print axioms Feedback.single_value
