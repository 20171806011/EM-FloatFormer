import Horizon
namespace Beacon
open Rolling

variable {r k d : Nat} {e : Rat}

def Twin (d n : Nat) (A B : Rule) :=
  Coding A n ∧ Coding B n ∧
  (∀ x y u v, label A n x=label B n u → label A n y=label B n v →
    ∀ w z : Word, Legal d w → Legal d z → w.length=z.length →
    gap (through A x w) (through A y w)=gap (through B u z) (through B v z))

theorem twins (s : Fit r k d) : Twin d (k*r) (hx r k d) (hy r k) :=
  ⟨code_full (pos s.toSize) (x_scan s),code_full (pos s.toSize) (y_scan s),
   fun x y u v a b _ _ h l t => pairwise (pos s.toSize) (npos s) (x_linear s) (y_linear s)
    (x_period s) (y_period s) x y u v a b h l t⟩

theorem abstract_equal (s : Fit r k d) (lo : 0≤e) (hi : e<1/8) (q : Nat) :
    (Names d (hx r k d) e q ↔ 2^(k*r)≤q) ∧ (Names d (hy r k) e q ↔ 2^(k*r)≤q) :=
  ⟨logical_names (pos s.toSize) (x_scan s) (fun _ h => (both_bounded s h).1)
      (x_reaches s) lo hi q,
    logical_names (pos s.toSize) (y_scan s) (fun _ h => (both_bounded s h).2)
      (y_reaches s) lo hi q⟩

theorem physical_bounds (s : Fit r k d) (lo : 0≤e) (hi : e<1/8) (b : Nat) :
    (k*(d-1)≤b → Works d (hx r k d) e b) ∧
    (Works d (hx r k d) e b →
       2*(d-1)≤b ∧ d*k<3*b ∧ ∀ t, 2≤t → d*k*(t-1)^t ≤ b*t^t) ∧
    (Works d (hy r k) e b ↔ d-1≤b) := by
  refine ⟨fun h => (transfer s lo hi b).mpr (realize_X s.toSize h),?_,y_exact s lo hi b⟩
  intro h
  have w := (transfer s lo hi b).mp h
  have a := weak (e:=0) (Q:=1) (by grind) (exact_ok (by grind) w)
  exact ⟨two_lower s.toSize a,third s.toSize a,fun _ q => rolling_bound s.toSize a q⟩

/-- The same witness works simultaneously for every rational precision
in the half-open interval, not a different alphabet per precision. -/
theorem fixed_family (m : Nat) :
    ∃ r k d, Fit r k d ∧ Twin d (k*r) (hx r k d) (hy r k) ∧
    ∀ e : Rat, 0≤e → e<1/8 →
      (∀ q, (Names d (hx r k d) e q ↔ 2^(k*r)≤q) ∧ (Names d (hy r k) e q ↔ 2^(k*r)≤q)) ∧
      (∀ b, Works d (hy r k) e b ↔ d-1≤b) ∧
      Works d (hx r k d) e (k*(d-1)) ∧
      (∀ b, Works d (hx r k d) e b → m*(d-1)<b) := by
  obtain ⟨r,k,d,s,w⟩ := parameters m
  refine ⟨r,k,d,s,twins s,?_⟩
  intro e lo hi
  refine ⟨abstract_equal s lo hi,y_exact s lo hi,
    (physical_bounds s lo hi _).1 (Nat.le_refl _),?_⟩
  intro b h
  have t := ((physical_bounds s lo hi b).2.1 h).2.1
  have z := Nat.mul_le_mul_right d (Nat.le_of_lt w)
  have l := Nat.mul_le_mul_left m (Nat.sub_le d 1)
  rw [Nat.mul_comm k d,Nat.mul_assoc] at z
  omega

end Beacon

#print axioms Beacon.twins
#print axioms Beacon.abstract_equal
#print axioms Beacon.physical_bounds
#print axioms Beacon.fixed_family
