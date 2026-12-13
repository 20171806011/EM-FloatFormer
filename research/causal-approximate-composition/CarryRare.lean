import CarryOrdered
import CarrySharp

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I : Type} [Fintype I] {q : Law I} {c : I → ℝ} {b : ℝ}

def throwAway : Channel I Unit := fun _ => pureLaw ()
def redraw (q : Law I) : Channel Unit I := fun _ => q

theorem redraw_exact (q : Law I) : outputLaw q throwAway (redraw q) = q := by
  apply test_ext
  intro f
  simp only [outputLaw,throwAway,redraw,follow,mix_test,val_const]

theorem redraw_context (q : Law I) :
    InContexts (⟨outputLaw q throwAway (redraw q),q⟩ : Pair I) (⟨q,q⟩ : Pair I) := by
  rw [redraw_exact]
  exact fun _ _ _ _ _ _ => le_rfl

/-- Tiny mass cannot make a forbidden edge usable. The minimum universal
slack for one-name exact resampling is the whole range of the bill. -/
theorem redraw_safe (full : ∀ x, 0 < q.p x) :
    Protected c b throwAway (redraw q) ↔ ∀ x y, c x ≤ c y+b := by
  rw [spend_test]
  exact ⟨fun h x y => h x () y ((pure_pos _ _).mpr rfl) (full y),
    fun h x _ y _ _ => h x y⟩

/-- A perfect read of a fresh fair bit is either bought or declined.
The conditional service probabilities form a complete strategy. -/
def UnitRange (f : I → ℝ) := ∀ i, 0 ≤ f i ∧ f i ≤ 1

def dangerous (c : I → ℝ) (b : ℝ) (i : I) : ℝ := if b < c i then 1 else 0

def breach (q : Law I) (c : I → ℝ) (b : ℝ) (f : I → ℝ) :=
  value q fun i => dangerous c b i * f i

def riskBit (q : Law I) (f : I → ℝ) := (1 - value q f)/2

def permits (c : I → ℝ) (b : ℝ) (f : I → ℝ) :=
  UnitRange f ∧ ∀ i, 0 < f i → c i ≤ b

def buySafe (c : I → ℝ) (b : ℝ) (i : I) := 1-dangerous c b i

theorem full_choice (q : Law I) (c : I → ℝ) (b : ℝ) :
    permits c b (buySafe c b) ∧
    riskBit q (buySafe c b) = value q (dangerous c b)/2 ∧
    ∀ f, permits c b f → riskBit q (buySafe c b) ≤ riskBit q f := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i
    simp only [buySafe,dangerous]
    split <;> norm_num
  · intro i p
    exact le_of_not_gt fun e => by simp [buySafe,dangerous,e] at p
  · unfold riskBit buySafe
    rw [val_sub,val_const]
    ring
  · intro f p
    have u : value q f ≤ value q (buySafe c b) := by
      apply val_mono
      intro i
      unfold buySafe dangerous
      split
      · rename_i k
        have z : f i ≤ 0 := le_of_not_gt fun a => k.not_ge (p.2 i a)
        linarith
      · simpa using (p.1 i).2
    unfold riskBit
    linarith

theorem hidden_stop (q : Law I) (e : ∃ i, b < c i) {r : ℝ}
    (h : permits c b (fun _ => r)) : r = 0 ∧ riskBit q (fun _ => r) = 1/2 := by
  obtain ⟨i,k⟩ := e
  have z := le_antisymm (le_of_not_gt fun a => k.not_ge (h.2 i a)) (h.1 i).1
  refine ⟨z,?_⟩
  change r = 0 at z
  rw [riskBit,val_const,z,sub_zero]

theorem hard_iff_zero (full : ∀ x, 0 < q.p x) {f : I → ℝ} (u : UnitRange f) :
    permits c b f ↔ breach q c b f = 0 := by
  constructor
  · intro h
    apply val_on
    intro i _
    unfold dangerous
    split
    · rename_i e
      have a := le_antisymm (le_of_not_gt fun w => e.not_ge (h.2 i w)) (u i).1
      rw [a,mul_zero]
    · rw [zero_mul]
  intro h
  refine ⟨u,fun i p => ?_⟩
  by_contra! e
  have a : 0 < q.p i * (dangerous c b i * f i) := by
    simp [dangerous,e]
    exact mul_pos (full i) p
  have g : 0 < breach q c b f := by
    refine a.trans_le (single_le_sum (f := fun j => q.p j * (dangerous c b j * f j))
      (fun j _ => ?_) (mem_univ i))
    exact mul_nonneg (q.nn j) (mul_nonneg (by unfold dangerous; split <;> norm_num) (u j).1)
  exact g.ne' h

theorem chance_loss (q : Law I) (c : I → ℝ) (b r : ℝ) :
    breach q c b (fun _ => r) = r * value q (dangerous c b) ∧
    riskBit q (fun _ => r) = (1-r)/2 := by
  constructor
  · unfold breach
    simp only [mul_comm _ r,val_mul]
  · rw [riskBit,val_const]

/-- With a stated violation allowance β, the unique optimal service
probability is min(1, β/danger). Hard zero tolerance is included. -/
theorem chance_solution (q : Law I) (c : I → ℝ) (b : ℝ) {β : ℝ} (a : 0 ≤ β)
    (h : 0 < value q (dangerous c b)) :
    let r := min 1 (β / value q (dangerous c b))
    0 ≤ r ∧ r ≤ 1 ∧ breach q c b (fun _ => r) ≤ β ∧
    riskBit q (fun _ => r) = (1-r)/2 ∧
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 → breach q c b (fun _ => x) ≤ β →
      (riskBit q (fun _ => r) ≤ riskBit q (fun _ => x) ∧
      (riskBit q (fun _ => r) = riskBit q (fun _ => x) ↔ x = r)) := by
  intro r
  refine ⟨le_min zero_le_one (div_nonneg a h.le),min_le_left _ _,?_,
    (chance_loss q c b r).2,?_⟩
  · rw [(chance_loss q c b r).1]
    exact (le_div_iff₀ h).mp (min_le_right _ _)
  · intro x _ e v
    rw [(chance_loss q c b x).1] at v
    have k : x ≤ r := le_min e ((le_div_iff₀ h).mpr v)
    rw [(chance_loss q c b r).2,(chance_loss q c b x).2]
    exact ⟨by linarith,⟨by intro; linarith,by intro; linarith⟩⟩

def binBill (N : ℝ) (x : Bool) := if x then N else 0

theorem rare_jump {p N : ℝ} (a : 0 < p) (d : p < 1) (z : 0 ≤ b) (k : b < N) :
    let r := toss p a.le d.le
    outputLaw r throwAway (redraw r) = r ∧
    ¬ Protected (binBill N) b throwAway (redraw r) ∧
    riskBit r (buySafe (binBill N) b) = p/2 ∧
    ∀ t, permits (binBill N) b (fun _ => t) →
      riskBit r (fun _ => t) - riskBit r (buySafe (binBill N) b) = (1-p)/2 := by
  intro r
  have full (i) : 0 < r.p i := by cases i <;> simp [r,toss] <;> linarith
  have q : riskBit r (buySafe (binBill N) b) = p/2 := by
    rw [(full_choice _ _ _).2.1]
    simp [value,dangerous,binBill,r,toss,k,z.not_gt]
  refine ⟨redraw_exact r,?_,q,?_⟩
  · intro g
    have w := (redraw_safe full).mp g true false
    simp [binBill] at w
    linarith
  · intro t h
    rw [q,(hidden_stop r ⟨true,k⟩ h).2]
    ring

/-- Positive mass on a previously impossible branch violates even a
policy-independent hard cap. There is no strictly positive TV radius. -/
theorem no_radius {p N : ℝ} (a : 0 < p) (d : p < 1) (k : b < N) (z : 0 ≤ b) :
    let r := toss p a.le d.le
    tv (⟨r,pureLaw false⟩ : Pair Bool) = p ∧
    (∀ i, 0 < (pureLaw false).p i → binBill N i ≤ b) ∧
    ∃ i, 0 < r.p i ∧ b < binBill N i := by
  intro r
  refine ⟨?_,?_,true,a,k⟩
  · simp [r,tv,tail,toss,pureLaw,pp,max_def,a.le,a.not_ge]
  · intro i h
    obtain rfl := (pure_pos _ _).mp h
    exact z

end Carry

#print axioms Carry.redraw_exact
#print axioms Carry.redraw_context
#print axioms Carry.redraw_safe
#print axioms Carry.full_choice
#print axioms Carry.hidden_stop
#print axioms Carry.hard_iff_zero
#print axioms Carry.chance_loss
#print axioms Carry.chance_solution
#print axioms Carry.rare_jump
#print axioms Carry.no_radius
