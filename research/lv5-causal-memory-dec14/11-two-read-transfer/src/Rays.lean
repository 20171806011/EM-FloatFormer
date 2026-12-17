import Chain

/-!
Exact short witnesses for an entire class of contracting systems.
A finite family of signed tests is closed under pullback of one letter
up to a monotone map which strictly shrinks every positive input.
Neither linearity nor a uniform contraction coefficient is needed here.
-/
noncomputable section
namespace Twin
variable {I J : Type}

structure Ladder (I J : Type) where
  val : J → List I → ℝ
  back : I → J → J
  phi : I → J → ℝ → ℝ
  mono : ∀ a j, Monotone (phi a j)
  zero : ∀ a j, phi a j 0 ≤ 0
  below : ∀ a j x, 0 < x → phi a j x < x
  law : ∀ a j w, val j (a::w) = phi a j (val (back a j) w)

namespace Ladder
variable (A : Ladder I J)

def record (j : J) (w : List I) : Prop :=
  0 < A.val j w ∧ ∀ v, v.length < w.length → A.val j v < A.val j w

theorem suffix {a : I} {j : J} {w : List I} (h : A.record j (a::w)) :
    A.record (A.back a j) w ∧ A.val j (a::w) < A.val (A.back a j) w := by
  have hp : 0 < A.val (A.back a j) w := by
    by_contra! hn
    have hz := (A.mono a j hn).trans (A.zero a j)
    rw [← A.law] at hz
    exact h.1.not_ge hz
  refine ⟨⟨hp,?_⟩,?_⟩
  · intro v hv
    have hx := h.2 (a::v) (by simpa using hv)
    rw [A.law,A.law] at hx
    exact (A.mono a j).reflect_lt hx
  rw [A.law]
  exact A.below _ _ _ hp

theorem disjoint_record {j : J} {w : List I} (h : A.record j w) :
    ∃ s : Finset J, s.card = w.length + 1 ∧
      ∀ k ∈ s, ∃ v : List I, v.length ≤ w.length ∧ A.val j w ≤ A.val k v := by
  classical
  induction w generalizing j with
  | nil => exact ⟨{j},by simp,by simp⟩
  | cons a w ih =>
    obtain ⟨hr,hlt⟩ := A.suffix h
    obtain ⟨s,hc,hs⟩ := ih hr
    have hout : j ∉ s := by
      intro hj
      obtain ⟨v,hv,hh⟩ := hs j hj
      exact (h.2 v (by simpa using hv)).not_ge (hlt.le.trans hh)
    refine ⟨insert j s,by rw [Finset.card_insert_of_notMem hout,hc]; simp,?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact ⟨a::w,le_rfl,le_rfl⟩
    obtain ⟨v,hv,hh⟩ := hs k hk
    exact ⟨v,by simp; omega,hlt.le.trans hh⟩

theorem finite_horizon [Fintype J] (j : J) {b : ℝ} (hb : 0 ≤ b) :
    (∀ w, A.val j w ≤ b) ↔ (∀ w, w.length < Fintype.card J → A.val j w ≤ b) := by
  classical
  refine ⟨fun H w _ => H w,?_⟩
  intro H
  by_contra! hn
  have hex : ∃ n : ℕ, ∃ w : List I, w.length = n ∧ b < A.val j w := by
    obtain ⟨w,hw⟩ := hn
    exact ⟨_,w,rfl,hw⟩
  obtain ⟨w,hw,hv⟩ := Nat.find_spec hex
  have hr : A.record j w := by
    refine ⟨hb.trans_lt hv,?_⟩
    intro v hlt
    have hmin := Nat.find_min hex (hw ▸ hlt : v.length < Nat.find hex)
    exact lt_of_le_of_lt (le_of_not_gt fun hg => hmin ⟨v,rfl,hg⟩) hv
  obtain ⟨s,hc,_⟩ := A.disjoint_record hr
  have hcard := Finset.card_le_univ s
  rw [hc] at hcard
  exact hv.not_ge (H w hcard)

end Ladder

namespace Chain
variable (P : Chain I)

/-- A finite signed ray representation of the centered accepting observable.
It only has to be exact on probability laws, not all real vectors. -/
structure Rays (J : Type) where
  read : J → Law → ℝ
  target : J
  accept : ∀ p : Law, validLaw p → read target p = p 0 - 1/7
  back : I → J → J
  scale : I → J → ℝ
  range : ∀ a j, 0 ≤ scale a j ∧ scale a j < 1
  pull : ∀ a j p, validLaw p →
    read j (P.step (some a) p) = scale a j * read (back a j) p

variable {P} {p : Law}

def rayLadder (R : P.Rays J) (hp : validLaw p) : Ladder I J where
  val j w := R.read j (P.run p (w.map some))
  back := R.back
  phi a j x := R.scale a j * x
  mono a j := fun _ _ hx => mul_le_mul_of_nonneg_left hx (R.range a j).1
  zero _ _ := by simp
  below a j x hx := (mul_lt_mul_of_pos_right (R.range a j).2 hx).trans_eq (one_mul _)
  law a j w := R.pull a j _ (P.run_law hp (w.map some))

theorem ray_bound [Fintype J] (R : P.Rays J) (hp : validLaw p) {b : ℝ} (hb : 0 ≤ b) :
    (∀ w : List I, P.run p (w.map some) 0 - 1/7 ≤ b) ↔
    (∀ w : List I, w.length < Fintype.card J → P.run p (w.map some) 0 - 1/7 ≤ b) := by
  have he (w : List I) : (rayLadder R hp).val R.target w =
        P.run p (w.map some) 0 - 1/7 := R.accept _ (P.run_law hp _)
  simpa only [he] using (rayLadder R hp).finite_horizon R.target hb

theorem short_check [Fintype J] (R : P.Rays J) (hp : validLaw p) :
    Fits (P.dial hp) Unit Bool Pair cutoff ↔
    (∀ w : List I, w.length < Fintype.card J → P.orbit p w 0 ≤ 1/7) := by
  have he (w : List I) : P.run p (w.map some) 0 - 1/7 ≤ 0 ↔ P.orbit p w 0 ≤ 1/7 := by
    rw [P.discount,←sub_nonpos (a:=P.orbit p w 0) (b:=(1:ℝ)/7)]
    have hpos : 0 < (1/2:ℝ)^w.length := by positivity
    exact ⟨fun h => le_of_not_gt (fun hg => (mul_pos hpos hg).not_ge h),
      mul_nonpos_of_nonneg_of_nonpos hpos.le⟩
  rw [P.hard_equivalence hp]
  simpa only [he,emptyAbove] using ray_bound R hp (le_refl 0)

end Chain
end Twin
