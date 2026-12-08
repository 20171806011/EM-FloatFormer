import Std

/-! The degree and cut calculations use finite uniform choices.  Physical bin
indices in the finite graph may first be shifted into the natural numbers. -/
namespace M3NearLossless

def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => total n f + f n

private theorem mono (n : Nat) (f g : Nat → Nat) (h : ∀ i < n, f i ≤ g i) :
    total n f ≤ total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total]
    exact Nat.add_le_add (ih (by intro i hi; exact h i (by omega))) (h n (by omega))

private theorem congrT (n : Nat) (f g : Nat → Nat) (h : ∀ i < n, f i = g i) :
    total n f = total n g := Nat.le_antisymm (mono _ _ _ (by grind)) (mono _ _ _ (by grind))

private theorem constant (n a : Nat) : total n (fun _ => a) = n*a := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total,ih,Nat.add_mul]

private theorem scale (n k : Nat) (f : Nat → Nat) :
    total n (fun i => k*f i) = k*total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total,ih,Nat.mul_add]

private theorem add (n : Nat) (f g : Nat → Nat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

private theorem swap (m n : Nat) (f : Nat → Nat → Nat) :
    total m (fun i => total n (f i)) = total n (fun j => total m (fun i => f i j)) := by
  induction m with
  | zero => simp [total, constant]
  | succ m ih => simp [total, ih, add]

/-- A deterministic representative whose deletion cost is at most the
uniform mean. Applied to a vertex, f(i) counts the neighbors far from i.
Its total is precisely the ordered long wedge count at that vertex. -/
theorem representative (n : Nat) (f : Nat → Nat) (hn : n ≠ 0) :
    ∃ i < n, n * f i ≤ total n f := by
  by_cases h : ∃ i < n, n*f i ≤ total n f
  · exact h
  · have hh : ∀ i < n, total n f+1 ≤ n*f i := by
      intro i hi
      by_cases h1 : n*f i ≤ total n f
      · exact (h ⟨i,hi,h1⟩).elim
      · omega
    have bound := mono n (fun _ => total n f+1) (fun i => n*f i) hh
    rw [constant, scale, Nat.mul_add] at bound
    omega

/-- Choosing representatives independently at all sufficiently high degree
vertices bounds their total lost incidences by their total long wedges.
Degrees below b are intentionally handled by a separate charge. -/
theorem center_charge (n b : Nat) (degree loss far : Nat → Nat)
    (h : ∀ i < n, degree i * loss i ≤ far i)
    (hdeg : ∀ i < n, b ≤ degree i) :
    b * total n loss ≤ total n far := by
  rw [←scale]
  exact mono _ _ _ fun i hi => Nat.le_trans
    (Nat.mul_le_mul_right _ (hdeg i hi)) (h i hi)

private theorem tail_shift (n : Nat) (f : Nat → Nat) :
    total n (fun i => f (i+1)) + f 0 = total n f + f n := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total]; omega

private theorem period_sum (b x : Nat) (f : Nat → Nat) (period : ∀ i, f (i+b) = f i) :
    total b (fun i => f (x+i)) = total b f := by
  induction x with
  | zero => simp
  | succ x ih =>
    have h := tail_shift b (fun i => f (x+i))
    dsimp at h
    rw [period, ih] at h
    have he := congrT b (fun i => f (x+1+i)) (fun i => f (x+(i+1))) (by intro i _; congr 1; omega)
    omega

private theorem after (n a : Nat) :
    total n (fun i => if a ≤ i then 1 else 0) = n-a := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, ih]; split <;> omega

/-- The exact number of origins modulo b for which two labels x and x+w
fall in different integer b-blocks is w, for w≤b. -/
theorem boundary_count (b x w : Nat) (hb : 0 < b) (hw : w ≤ b) :
    total b (fun k => if (x+k)/b = (x+k+w)/b then 0 else 1) = w := by
  let f := fun u : Nat => if b ≤ u%b+w then 1 else 0
  have each (i : Nat) : (if (x+i)/b = (x+i+w)/b then 0 else 1) = f (x+i) := by
    by_cases he : w=b
    · subst w
      simp [f, Nat.add_div_right _ hb]
    · have hwb := Nat.mod_eq_of_lt (show w < b by omega)
      rw [Nat.add_div (a := x+i) (b := w) hb, hwb]
      simp [Nat.div_eq_of_lt (show w < b by omega), f]
      split <;> simp_all
  have pp (u : Nat) : f (u+b) = f u := by simp [f]
  calc
    _ = total b (fun i => f (x+i)) := congrT _ _ _ (by intro i _; exact each i)
    _ = total b f := period_sum _ _ _ pp
    _ = total b (fun i => if b-w ≤ i then 1 else 0) := by
      apply congrT
      intro i hi
      simp only [f, Nat.mod_eq_of_lt hi]
      split <;> split <;> omega
    _ = _ := by rw [after]; omega

/-- There is a single global origin with small weighted boundary loss.
Use one choice on each physical axis; weight is surviving incident degree. -/
theorem choose_origin (b n : Nat) (x w weight : Nat → Nat)
    (hb : 0 < b) (hw : ∀ i < n, w i ≤ b) :
    ∃ k < b, b * total n (fun i => (if (x i+k)/b=(x i+k+w i)/b then 0 else 1)*weight i)
      ≤ total n (fun i => w i*weight i) := by
  let h := fun k i => (if (x i+k)/b=(x i+k+w i)/b then 0 else 1)*weight i
  obtain ⟨k,hk,hbnd⟩ := representative b (fun k => total n (h k)) (by omega)
  rw [swap] at hbnd
  have hh := congrT n (fun i => total b (fun j => h j i)) (fun i => w i*weight i) (by
    intro i hi
    simp only [h]
    rw [show (fun j => (if (x i+j)/b=(x i+j+w i)/b then 0 else 1)*weight i) =
             (fun j => weight i*(if (x i+j)/b=(x i+j+w i)/b then 0 else 1)) from funext (fun _ => Nat.mul_comm _ _)]
    rw [scale,boundary_count _ _ _ hb (hw i hi),Nat.mul_comm])
  exact ⟨k,hk,hh ▸ hbnd⟩

/-- A physical vertex owned by one tile is counted at most once. -/
theorem unique_owner (n : Nat) (active : Nat → Bool) (o : Nat)
    (h : ∀ i < n, active i = true → i=o) :
    total n (fun i => if active i then 1 else 0) ≤ 1 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total]
    cases hn : active n with
    | false => simp; exact ih (by intro i hi; exact h i (by omega))
    | true =>
      have ho := h n (by omega) hn
      have hz := congrT n (fun i => if active i then 1 else 0) (fun _ => 0) (by
        intro i hi
        cases hv : active i with
        | false => rfl
        | true => have he := h i (by omega) hv; omega)
      simp only [constant, Nat.mul_zero] at hz
      simp [hz]

#print axioms representative
#print axioms center_charge
#print axioms boundary_count
#print axioms choose_origin
#print axioms unique_owner
/-- Sum both copies (rows and columns) of this count for the physical
incidence budget of all occupied tiles. -/
theorem owner_budget (n tiles : Nat) (active : Nat → Nat → Bool) (owner : Nat → Nat)
    (h : ∀ v < n, ∀ t < tiles, active v t = true → t=owner v) :
    total tiles (fun t => total n (fun v => if active v t then 1 else 0)) ≤ n := by
  rw [swap]
  have b := mono n (fun v => total tiles (fun t => if active v t then 1 else 0)) (fun _ => 1)
    (by intro v hv; exact unique_owner _ _ _ (h v hv))
  simpa [constant] using b

/-- One dense child exists when disjoint vertex ownership bounds the summed
vertex budget. This weighted pigeonhole statement includes empty tiles. -/
theorem dense_child (tiles a b : Nat) (v e : Nat → Nat) (hv : 0 < total tiles v)
    (hempty : ∀ i < tiles, v i = 0 → e i = 0)
    (h : a * total tiles v ≤ b * total tiles e) :
    ∃ i < tiles, 0 < v i ∧ a*v i ≤ b*e i := by
  by_cases he : ∃ i < tiles, 0 < v i ∧ a*v i ≤ b*e i
  · exact he
  · have all (i : Nat) (hi : i < tiles) :
        b*e i+(if 0 < v i then 1 else 0) ≤ a*v i := by
      by_cases h0 : 0 < v i
      · have h1 : ¬a*v i ≤ b*e i := fun hh => he ⟨i,hi,h0,hh⟩
        simp [h0]; omega
      · have ze : v i = 0 := by omega
        simp [ze,hempty i hi ze]
    have bnd := mono tiles _ _ all
    rw [add,scale,scale] at bnd
    have ones : total tiles (fun i => if 0 < v i then 1 else 0) = 0 := by omega
    have nonempty (m : Nat) (h0 : total m (fun i => if 0 < v i then 1 else 0) = 0) :
        total m v = 0 := by
      induction m with
      | zero => rfl
      | succ m ih =>
        simp only [total] at *
        split at h0 <;> omega
    have := nonempty tiles ones
    omega

/- Uniform multiplicative error over a finite horizon; instantiate in the
reals with x=4 theta and cast the horizon via repeated addition. -/
section Ordered
open Std Lean.Grind
variable {S : Type} [CommRing S] [LE S] [LT S] [LawfulOrderLT S]
  [IsLinearOrder S] [OrderedRing S]
def accumulated (n : Nat) (x : S) : S :=
  match n with
  | 0 => 0
  | k+1 => accumulated k x + x

theorem bernoulli_horizon (n : Nat) (x : S) (hx : 0 ≤ x) (hu : x ≤ 1) :
    1 - accumulated n x ≤ (1-x)^n := by
  have nonneg (j : Nat) : 0 ≤ accumulated j x := by
    induction j with
    | zero => simp [accumulated,le_refl]
    | succ j ih => simp only [accumulated]; grind
  induction n with
  | zero => simp only [accumulated]; grind
  | succ n ih =>
    have mul := OrderedRing.mul_le_mul_of_nonneg_right ih (show 0 ≤ 1-x by grind)
    have cross := OrderedRing.mul_nonneg (nonneg n) hx
    simp only [accumulated,Semiring.pow_succ]
    grind
end Ordered

#print axioms owner_budget
#print axioms dense_child
#print axioms bernoulli_horizon

end M3NearLossless
