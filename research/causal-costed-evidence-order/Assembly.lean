import Atom

noncomputable section
namespace Buy
open Finset

variable {I J : Type} [Fintype I] [Fintype J]

/-- Ex ante optional-both value against a known table; v is the post-both
    gross optimum aggregated by the first receipt. -/
def ask (r first next : ℝ) (n h v : I → ℝ) : ℝ :=
  (∑ i, max (gain r (n i) (h i)) (v i - next * n i)) - first

theorem ask_mono (r a b : ℝ) (n h : I → ℝ) {u v : I → ℝ}
    (hv : ∀ i, u i ≤ v i) : ask r a b n h u ≤ ask r a b n h v := by
  unfold ask
  exact sub_le_sub (sum_le_sum fun i _ => max_le_max le_rfl
    (sub_le_sub (hv i) le_rfl)) le_rfl

def rows (w : I → J → ℝ) : I → ℝ := fun i => ∑ j, w i j
def cols (w : I → J → ℝ) : J → ℝ := fun j => ∑ i, w i j
def prizes (r : ℝ) (n h : I → J → ℝ) := fun i j => gain r (n i j) (h i j)
def merge (A : I → Mix) (t : Mix) := fun i => inner (A i) t
def compact (v : I → J → Mix) := fun i k => ∑ j, v i j k

omit [Fintype I] in
/-- A table of knot masses has the advertised score and first moments. -/
theorem compact_total (v : I → J → Mix) :
    (fun i => total (compact v i)) = rows (fun i j => total (v i j)) := by
  funext i
  exact sum_comm

omit [Fintype I] in
theorem compact_inner (v : I → J → Mix) (t : Mix) :
    merge (compact v) t = rows (fun i j => inner (v i j) t) := by
  funext i
  simp only [merge,compact,inner,rows,sum_mul]
  rw [sum_comm]

theorem glue_one (a : I → ℝ) (b : J → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (same : ∑ i, a i = ∑ j, b j) :
    ∃ w : I → J → ℝ, (∀ i j, 0 ≤ w i j) ∧ rows w = a ∧ cols w = b := by
  by_cases z : ∑ i, a i = 0
  · refine ⟨fun _ _ => 0,fun _ _ => le_rfl,?_,?_⟩
    · funext i
      have h : a i ≤ ∑ k, a k := single_le_sum (fun k _ => ha k) (mem_univ i)
      simp [rows]; linarith [ha i]
    · funext j
      have h : b j ≤ ∑ k, b k := single_le_sum (fun k _ => hb k) (mem_univ j)
      simp [cols]; linarith [hb j]
  refine ⟨fun i j => (a i * b j) * (∑ k, a k)⁻¹,?_,?_,?_⟩
  · exact fun i j => mul_nonneg (mul_nonneg (ha i) (hb j))
      (inv_nonneg.mpr (sum_nonneg fun k _ => ha k))
  · funext i
    unfold rows
    rw [← sum_mul,← mul_sum,← same,mul_assoc,mul_inv_cancel₀ z,mul_one]
  · funext j
    unfold cols
    rw [← sum_mul,← sum_mul,mul_comm _ (b j),mul_assoc,mul_inv_cancel₀ z,mul_one]

/-- For synchronized rows and columns one can use one joint table, not
    a different conditional table chosen for each of the two orders. -/
theorem glue (A : I → Mix) (B : J → Mix) (ha : ∀ i k, 0 ≤ A i k)
    (hb : ∀ j k, 0 ≤ B j k) (same : ∀ k, ∑ i, A i k = ∑ j, B j k) :
    ∃ v : I → J → Mix, (∀ i j k, 0 ≤ v i j k) ∧
      compact v = A ∧ compact (fun j i => v i j) = B := by
  have h (k : Fin 4) := glue_one (fun i => A i k) (fun j => B j k)
    (fun i => ha i k) (fun j => hb j k) (same k)
  choose w pos x y using h
  exact ⟨fun i j k => w k i j,fun i j k => pos k i j,
    funext fun i => funext fun k => congrFun (x k) i,
    funext fun j => funext fun k => congrFun (y k) j⟩

def fits (r : ℝ) (n h : I → ℝ) (A : I → Mix) : Prop :=
  (∀ i k, 0 ≤ A i k) ∧ (fun i => total (A i)) = n ∧ merge A (knot r) = h

def audit (n h : I → ℝ) (m g : J → ℝ) (w z : I → J → ℝ) : Prop :=
  (∀ i j, 0 ≤ z i j ∧ z i j ≤ w i j) ∧
  rows w = n ∧ rows z = h ∧ cols w = m ∧ cols z = g

omit [Fintype I] in
theorem projected (r : ℝ) (w z : I → J → ℝ) (v : I → J → Mix)
    (nn : ∀ i j k, 0 ≤ v i j k) (hw : ∀ i j, total (v i j) = w i j)
    (hz : ∀ i j, inner (v i j) (knot r) = z i j)
    (hg : ∀ i j, inner (v i j) (worth r) = gain r (w i j) (z i j)) :
    fits r (rows w) (rows z) (compact v) ∧
    merge (compact v) (worth r) = rows (prizes r w z) := by
  refine ⟨⟨fun i k => sum_nonneg fun j _ => nn i j k,?_,?_⟩,?_⟩
  · rw [compact_total]; simp [hw]
  · rw [compact_inner]; simp [hz]
  · rw [compact_inner]; simp [hg]; rfl

omit [Fintype I] in
theorem recovered {r : ℝ} (l : 0 ≤ r) (u : r ≤ 1/2)
    (n h : I → ℝ) (v : I → J → Mix)
    (nn : ∀ i j k, 0 ≤ v i j k) (ok : fits r n h (compact v)) :
    let w := fun i j => total (v i j)
    let z := fun i j => inner (v i j) (knot r)
    rows w = n ∧ rows z = h ∧
    (∀ i, rows (prizes r w z) i ≤ merge (compact v) (worth r) i) := by
  dsimp only
  rw [← compact_total,← compact_inner,compact_inner v (worth r)]
  exact ⟨ok.2.1,ok.2.2,fun i => sum_le_sum fun j _ =>
    (hidden_knot l u (v i j) (nn i j)).2.2⟩

/-- Exact equivalence between two simultaneous order-value caps over full
    tables, and two caps over linear-size four-knot marginal tables. -/
theorem paid_equiv {r : ℝ} (l : 0 < r) (u : r < 1/2)
    (a b x y : ℝ) (n h : I → ℝ) (m g : J → ℝ) :
    (∃ w z, audit n h m g w z ∧ ask r a b n h (rows (prizes r w z)) ≤ x ∧
      ask r b a m g (cols (prizes r w z)) ≤ y) ↔
    (∃ A B, fits r n h A ∧ fits r m g B ∧ (∀ k, ∑ i, A i k = ∑ j, B j k) ∧
      ask r a b n h (merge A (worth r)) ≤ x ∧ ask r b a m g (merge B (worth r)) ≤ y) := by
  constructor
  · rintro ⟨w,z,⟨hn,rfl,rfl,rfl,rfl⟩,hx,hy⟩
    have hh (i : I) (j : J) := split_atom l u (hn i j).1 (hn i j).2
    choose v nv hw hz hg using hh
    have a1 := projected r w z v nv hw hz hg
    have b1 := projected r (fun j i => w i j) (fun j i => z i j) (fun j i => v i j)
      (fun j i => nv i j) (fun j i => hw i j) (fun j i => hz i j) (fun j i => hg i j)
    refine ⟨_,_,a1.1,b1.1,fun _ => sum_comm,?_,?_⟩
    · rw [a1.2]; exact hx
    · rw [b1.2]; exact hy
  · rintro ⟨A,B,ha,hb,hk,hx,hy⟩
    obtain ⟨v,nv,rfl,rfl⟩ := glue A B ha.1 hb.1 hk
    obtain ⟨r1,r2,r3⟩ := recovered l.le u.le n h v nv ha
    obtain ⟨c1,c2,c3⟩ := recovered l.le u.le m g (fun j i => v i j) (fun j i => nv i j) hb
    exact ⟨_,_,⟨fun i j => ⟨(hidden_knot l.le u.le _ (nv i j)).1,
      (hidden_knot l.le u.le _ (nv i j)).2.1⟩,r1,r2,c1,c2⟩,
      (ask_mono r a b n h r3).trans hx,(ask_mono r b a m g c3).trans hy⟩

end Buy
end
#print axioms Buy.ask_mono
#print axioms Buy.compact_total
#print axioms Buy.compact_inner
#print axioms Buy.glue_one
#print axioms Buy.glue
#print axioms Buy.projected
#print axioms Buy.recovered
#print axioms Buy.paid_equiv
