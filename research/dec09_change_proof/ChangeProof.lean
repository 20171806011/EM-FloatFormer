import Std
namespace ChangeProof

def score (base : Int) (m k : Nat) : Int := base + 2*(k:Int) - (m:Int)

theorem score_bounds (a : Int) (m k : Nat) (h : k ≤ m) :
    a-m ≤ score a m k ∧ score a m k ≤ a+m := by
  unfold score
  omega

theorem robust_keep (a : Int) (m : Nat) :
    (∀ k : Nat, k≤m → 0≤score a m k) ↔ 0≤a-m := by
  constructor
  · intro h
    have hk := h 0 (by omega)
    unfold score at hk
    omega
  · intro h k hk
    have hb := (score_bounds a m k hk).1
    omega

theorem robust_reverse (a : Int) (m : Nat) :
    (∀ k : Nat, k≤m → score a m k<0) ↔ a+m<0 := by
  constructor
  · intro h
    have hk := h m (by omega)
    unfold score at hk
    omega
  · intro h k hk
    have hb := (score_bounds a m k hk).2
    omega

theorem indistinguishable_binary_floor (p den : Nat) (h : p≤den) :
    den ≤ 2 * max p (den-p) := by omega

/-- A transcript of q distinct audits with j plus signs can be completed
to a panel of m hidden signs with k plus signs precisely when the supplies
of both signs cover the observed demands. -/
def supports (m k q j : Nat) : Prop := j≤q ∧ j≤k ∧ q-j≤m-k

theorem sample_supports_overlap (m lo hi q : Nat)
    (hlo : lo < hi) (hhi : hi ≤ m) (hq : q ≤ m) :
    (∃ j : Nat, supports m lo q j ∧ supports m hi q j) ↔
      q ≤ m - (hi-lo) := by
  constructor
  · intro h
    rcases h with ⟨j,h1,h2⟩
    unfold supports at h1 h2
    omega
  · intro h
    refine ⟨min q lo,?_,?_⟩
    all_goals unfold supports
    all_goals omega

theorem centered_zero_read_boundary (k g q : Nat) (hg : g≤k) (hq : q≤2*k+1) :
    (∃ j : Nat, supports (2*k+1) (k-g) q j ∧ supports (2*k+1) (k+g+1) q j)
      ↔ q≤2*(k-g) := by
  rw [sample_supports_overlap (2*k+1) (k-g) (k+g+1) q (by omega) (by omega) hq]
  omega

theorem decisive_majority (k g q j : Nat) (hg : g≤k) (h : 2*(k-g)<q) :
    (supports (2*k+1) (k+g+1) q j → q<2*j) ∧
    (supports (2*k+1) (k-g) q j → 2*j<q) := by
  unfold supports
  omega

theorem plus_certification_condition (k g q j : Nat) (hg : g≤k)
    (hp : supports (2*k+1) (k+g+1) q j) :
    ¬supports (2*k+1) (k-g) q j ↔ k-g<j := by
  unfold supports at hp ⊢
  omega

theorem penultimate_no_gap (k j : Nat) :
    (supports (2*k+1) k (2*k) j ∧ supports (2*k+1) (k+1) (2*k) j)
      ↔ j=k := by
  unfold supports
  omega

theorem positive_old_margins_need_magnitude (a b : Int) (h : a<b) :
    score (a-b) 0 0 < 0 ∧ 0 ≤ score (b-b) 0 0 := by
  unfold score
  omega

/-- Standard Pascal recurrence, truncated above the diagonal. -/
def choose : Nat → Nat → Nat
  | 0, j => if j=0 then 1 else 0
  | _n+1, 0 => 1
  | n+1, j+1 => if j≤n then choose n j + choose n (j+1) else 0

def baseWeight (m n q j : Nat) : Nat :=
  if j≤q then choose n j * choose (m-n) (q-j) else 0

theorem m11_likelihood_order : ∀ (g : Fin 6) (q j : Fin 12),
    (2*j.val ≤ q.val →
      baseWeight 11 (6+g.val) q.val j.val ≤ baseWeight 11 (5-g.val) q.val j.val) ∧
    (q.val ≤ 2*j.val →
      baseWeight 11 (5-g.val) q.val j.val ≤ baseWeight 11 (6+g.val) q.val j.val) := by decide

/-- In the one-away-from-a-complete-audit case, wrong forced decisions
are only half of the ambiguous count. The exact risk is 102/404. -/
theorem penultimate_m101_risk : 4*101 = 404 ∧ 101+1 = 102 ∧
    (4*102>404) ∧ (100*102<26*404) := by decide

#print axioms score_bounds
#print axioms robust_keep
#print axioms robust_reverse
#print axioms indistinguishable_binary_floor
#print axioms sample_supports_overlap
#print axioms centered_zero_read_boundary
#print axioms decisive_majority
#print axioms plus_certification_condition
#print axioms penultimate_no_gap
#print axioms positive_old_margins_need_magnitude
#print axioms m11_likelihood_order
#print axioms penultimate_m101_risk
end ChangeProof
