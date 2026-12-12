import CarrySlopes

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J K E : Type} [Fintype I] [Fintype J] [Fintype K]

variable {c d : ℝ}

/-- Separate d guarantees cost at most 2d under prefix-dependent mode selection. -/
theorem twice_modes [Fintype E] {A : E → Pair I} {B : Pair J} (n : 0 ≤ d)
    (pa : ∀ e, Shared (A e)) (pb : Shared B)
    (s : ∀ e, ContextBound (fun _ : Unit => A e) B d) :
    ContextBound A B (2*d) := by
  refine (all_margins (by linarith) pa pb).mpr ⟨d,n,by linarith,?_⟩
  intro e z k
  obtain ⟨b,p,t,u⟩ := (all_margins n (fun _ => pa e) pb).mp (s e)
  linarith only [u () z k,p,mul_le_mul_of_nonneg_right t (knot_nonneg k)]

def mirror (p : 0 < c) : Pair Bool where
  left := ⟨fun i => (if i then 1 else c)/(1+c),
    fun i => by cases i <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> positivity,
    by rw [Fintype.sum_bool,← add_div]; simp [ne_of_gt (show 0 < 1+c by linarith)]⟩
  right := ⟨fun i => (if i then c else 1)/(1+c),
    fun i => by cases i <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> positivity,
    by rw [Fintype.sum_bool,← add_div]; simp [add_comm c,ne_of_gt (show 0 < 1+c by linarith)]⟩

theorem mirror_shared (p : 0 < c) : Shared (mirror p) := by
  intro i _
  cases i <;> simp only [mirror,ite_true,Bool.false_eq_true,ite_false] <;> positivity

theorem mirror_grid (p : 0 < c) (z : ℝ) :
    z ∈ knots (mirror p) ↔ z = 0 ∨ z = c ∨ z = 1/c := by
  have n : 0 < 1+c := by linarith
  have l : odds (mirror p) false = c := by
    simp only [odds,mirror,Bool.false_eq_true,ite_false]
    field_simp
  have r : odds (mirror p) true = 1/c := by
    simp only [odds,mirror,ite_true]
    field_simp
  simp [knots,Fintype.univ_bool,l,r,or_comm]

theorem mirror_rows (p : 0 < c) (h : c ≤ 1) :
    profile (mirror p) c = 1-c ∧ tail (mirror p) c 1 = 0 := by
  have n : 0 < 1+c := by linarith
  have w : c*(1/(1+c)) = c/(1+c) := by ring
  have y : 1/(1+c)-c*(c/(1+c)) = 1-c := by field_simp; ring
  have g : c*(c/(1+c))-1/(1+c) = c-1 := by linarith
  simp only [profile,tail,Fintype.sum_bool,one_mul,mirror,ite_true,Bool.false_eq_true,ite_false,
    w,y,g,pp_zero _ (sub_nonpos.mpr h),pp_id _ (sub_nonneg.mpr h),sub_self,
    pp_zero 0 le_rfl,add_zero,and_self]

theorem mirror_tests (A : Pair I) (p : 0 < c) (h : c ≤ 1) {a b : ℝ} (n : 0 ≤ a) :
    AtKnots A (mirror p) a b ↔
      tail A 1 c - (1-c) ≤ a + b*c ∧ tail A c 1 ≤ c*a + b := by
  obtain ⟨l,r⟩ := mirror_rows p h
  have w (X : Type) [Fintype X] (D : Pair X) :
      c*profile D (1/c) = tail D c 1 := by
    rw [← tail_scaled _ p.le,mul_div_cancel₀ 1 p.ne']
  constructor
  · intro t
    have u := t c ((mirror_grid p _).mpr (Or.inr (Or.inl rfl)))
    have v := mul_le_mul_of_nonneg_left
      (t (1/c) ((mirror_grid p _).mpr (Or.inr (Or.inr rfl)))) p.le
    rw [l] at u
    rw [mul_add,mul_add,w,w,r,mul_left_comm c b,mul_div_cancel₀ 1 p.ne'] at v
    exact ⟨by unfold profile at u; linarith,by linarith⟩
  rintro ⟨u,v⟩ z k
  rcases (mirror_grid p z).mp k with rfl|rfl|rfl
  · rw [profile_zero,profile_zero,mul_zero]; linarith
  · rw [l]; unfold profile; linarith
  · apply le_of_mul_le_mul_left _ p
    rw [mul_add,mul_add,w,w,r,mul_left_comm c b,mul_div_cancel₀ 1 p.ne']
    linarith

def opposite (A : Bool → Pair I) (c : ℝ) :=
  tail (A false) 1 c - (1-c) = c/4 ∧ tail (A false) c 1 = 0 ∧
  tail (A true) 1 c - (1-c) = 0 ∧ tail (A true) c 1 = c/4

theorem isolated_modes {A : Bool → Pair I} (pa : ∀ e, Shared (A e)) (p : 0 < c) (h : c ≤ 1)
    (pr : opposite A c) (e : Bool) (nd : 0 ≤ d) :
    ContextBound (fun _ : Unit => A e) (mirror p) d ↔ c/4 ≤ d := by
  rw [all_margins nd (fun _ => pa e) (mirror_shared p)]
  obtain ⟨x,y,u,v⟩ := pr
  constructor
  · rintro ⟨b,nb,w,t⟩
    have m := (mirror_tests (A e) p h (sub_nonneg.mpr w)).mp (t ())
    cases e
    · linarith [m.1,mul_le_mul_of_nonneg_left h nb]
    · linarith [m.2,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr w)]
  intro k
  cases e
  · refine ⟨0,le_rfl,nd,fun _ => (mirror_tests _ p h (by linarith)).mpr ?_⟩
    exact ⟨by linarith,by linarith [mul_nonneg p.le nd]⟩
  · refine ⟨d,nd,le_rfl,fun _ => (mirror_tests _ p h (by linarith)).mpr ?_⟩
    exact ⟨by linarith [mul_nonneg nd p.le],by linarith⟩

theorem joined_modes {A : Bool → Pair I} (pa : ∀ e, Shared (A e)) (p : 0 < c) (h : c ≤ 1)
    (pr : opposite A c) (nd : 0 ≤ d) :
    ContextBound A (mirror p) d ↔ c/(2*(1+c)) ≤ d := by
  rw [all_margins nd pa (mirror_shared p),div_le_iff₀ (by positivity : 0 < 2*(1+c))]
  obtain ⟨x,y,u,v⟩ := pr
  constructor
  · rintro ⟨b,_,w,t⟩
    have l := (mirror_tests _ p h (sub_nonneg.mpr w)).mp (t false)
    have r := (mirror_tests _ p h (sub_nonneg.mpr w)).mp (t true)
    linarith only [l.1,r.2,x,v]
  intro k
  refine ⟨d/2,by linarith,by linarith,fun e => (mirror_tests _ p h (by linarith)).mpr ?_⟩
  cases e <;> constructor <;> linarith

theorem binary_joint_witness {A : Bool → Pair I} (p : 0 < c) (h : c ≤ 1)
    (pr : opposite A c) :
    let C := mirror p
    (∑ i, tail (A (!i)) (C.left.p i) (C.right.p i)) = fixed C C + c/(2*(1+c)) := by
  intro C
  have n : 0 < 1+c := by positivity
  have m : 0 ≤ 1/(1+c) := by positivity
  have w : c/(1+c) = (1/(1+c))*c := by ring
  obtain ⟨l,r⟩ := mirror_rows p h
  obtain ⟨a,_,_,b⟩ := pr
  have k (X : Type) [Fintype X] (D : Pair X) :
      tail D (c/(1+c)) (1/(1+c)) = (1/(1+c))*tail D c 1 := by
    rw [← tail_scale _ m,mul_one,← w]
  change tail C 1 c = 1-c at l
  change tail C c 1 = 0 at r
  rw [fixed,Fintype.sum_bool,Fintype.sum_bool]
  change tail (A false) (1/(1+c)) (c/(1+c)) + tail (A true) (c/(1+c)) (1/(1+c))
      = tail C (1/(1+c)) (c/(1+c)) + tail C (c/(1+c)) (1/(1+c)) + c/(2*(1+c))
  rw [k,k,w,tail_scaled _ m,tail_scaled _ m,profile,profile,b,l,r]
  field_simp
  linarith only [a]

theorem approaches_two (k : ℝ) (small : k < 2) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/2 ∧ k*(c/4) < c/(2*(1+c)) := by
  let c := min (1/2 : ℝ) ((2-k)/4)
  have p : 0 < c := lt_min (by norm_num) (by linarith)
  have u : c ≤ (2-k)/4 := min_le_right _ _
  refine ⟨c,p,min_le_left _ _,(lt_div_iff₀ (by positivity)).mpr ?_⟩
  have w : k*(1+c) < 2 := by linarith [mul_lt_mul_of_pos_right small p]
  linarith only [mul_lt_mul_of_pos_right w p]

end Carry

#print axioms Carry.twice_modes
#print axioms Carry.mirror_shared
#print axioms Carry.mirror_grid
#print axioms Carry.mirror_rows
#print axioms Carry.mirror_tests
#print axioms Carry.isolated_modes
#print axioms Carry.joined_modes
#print axioms Carry.binary_joint_witness
#print axioms Carry.approaches_two
