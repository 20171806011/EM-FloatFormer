import Gears
noncomputable section
namespace Marginal

variable {d w v s t a b r y : ℝ} {p P : ℕ}

def dyad (d w : ℝ) := ∃ n : ℕ, w=d*(1/2)^n
def multiple (u w : ℝ) := ∃ k : ℤ, u = k*w
def aligned (t s w : ℝ) := multiple (t-s) w

theorem shrink_period (h : dyad d w) : multiple d w := by
  obtain ⟨n,rfl⟩ := h
  refine ⟨(2:ℤ)^n,?_⟩
  push_cast
  rw [mul_left_comm,← mul_pow]
  norm_num

theorem nested (f : dyad d w) (g : dyad d v) (wv : w ≤ v) (hd : 0 < d) :
    multiple v w := by
  obtain ⟨n,rfl⟩ := f
  obtain ⟨m,rfl⟩ := g
  apply shrink_period
  rcases le_total m n with h|h
  · refine ⟨n-m,?_⟩
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le h]
  refine ⟨0,?_⟩
  rw [pow_zero,mul_one]
  exact le_antisymm wv
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) hd.le)

theorem mult_trans (f : multiple v w) (g : multiple a v) : multiple a w := by
  obtain ⟨k,z⟩ := f
  obtain ⟨j,h⟩ := g
  exact ⟨j*k,by rw [h,z]; push_cast; ring⟩

theorem coarse_room (f : aligned t s w) (g : aligned t a v)
    (dvw : multiple v w) (hw : 0 < w) (inside : s < a+v) : s+w ≤ a+v := by
  obtain ⟨i,h⟩ := f
  obtain ⟨j,k⟩ := mult_trans dvw g
  obtain ⟨m,l⟩ := dvw
  have u : a+v-s = ((i-j+m:ℤ):ℝ)*w := by
    push_cast
    linarith
  have hp : 0 < ((i-j+m:ℤ):ℝ) := pos_of_mul_pos_left (by linarith) hw.le
  have ip : (0:ℤ) < i-j+m := by exact_mod_cast hp
  have q : (1:ℝ) ≤ ((i-j+m:ℤ):ℝ) := by exact_mod_cast (show 1 ≤ i-j+m by omega)
  linarith [le_mul_of_one_le_left hw.le q]

theorem alignment_exists (t y : ℝ) (hw : 0 < w) :
    ∃ s, aligned t s w ∧ s ≤ y ∧ y < s+w := by
  let k := ⌈(t-y)/w⌉
  have a : t-y ≤ k*w := (div_le_iff₀ hw).mp (Int.le_ceil _)
  have b := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one ((t-y)/w)) hw
  rw [add_mul,div_mul_cancel₀ _ hw.ne',one_mul] at b
  change (k:ℝ)*w < t-y+w at b
  exact ⟨t-k*w,⟨k,by ring⟩,by linarith,by linarith⟩

/-- One alignment identity for ordinary steps and wraparound. -/
theorem cyclic_shift (i : Fin P) (f : aligned i.val s w)
    (q : multiple P w) (e : multiple b w) :
    aligned (tick i).val (s+(1+b)) w := by
  obtain ⟨k,h⟩ := f
  obtain ⟨n,g⟩ := q
  obtain ⟨m,v⟩ := e
  let l := (i.val+1)/P
  have z : ((tick i).val:ℝ)+(P:ℝ)*l = i.val+1 := by
    exact_mod_cast Nat.mod_add_div (i.val+1) P
  refine ⟨k-n*l-m,?_⟩
  push_cast
  rw [g] at z
  linarith

structure Patch (p : ℕ) (t d r s w : ℝ) : Prop where
  depth : dyad d w
  loc : aligned t s w
  size : fits p r s w

structure Full (p : ℕ) (t d r s w : ℝ) : Prop extends Patch p t d r s w where
  maximal : ∀ a v, Patch p t d r a v → a ≤ s → s < a+v → v ≤ w

theorem tiny_patch (t : ℝ) (hp : 0 < p) (hd : 0 < d) (hr : 0 < r)
    (hy : 0 < y) :
    ∃ n : ℕ, ∃ a, Patch p t d r a (d*(1/2)^n) ∧ a ≤ y ∧ y < a+d*(1/2)^n := by
  let u := phi p (y/2)
  have u0 : 0 < u := phi_pos _ _
  have ul : y/2*u^p=1 := phi_law hp (by positivity)
  obtain ⟨n,h⟩ := exists_pow_lt_of_lt_one
    (show 0 < min (y/2) (r*(y/2)/u) / d by positivity) (by norm_num : (1:ℝ)/2 < 1)
  let w := d*(1/2)^n
  have w0 : 0 < w := by unfold w; positivity
  have q : w < min (y/2) (r*(y/2)/u) := by
    rw [lt_div_iff₀ hd] at h
    unfold w
    linarith
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp q
  rw [lt_div_iff₀ u0] at h₂
  obtain ⟨a,b,c,e⟩ := alignment_exists t y w0
  have z : y/2 ≤ a := by linarith
  have a0 : 0 < a := by linarith
  refine ⟨n,a,⟨⟨n,rfl⟩,b,⟨a0,w0,?_⟩⟩,c,e⟩
  change w^p ≤ _
  calc
    _ = (y/2)*(w*u)^p := by rw [mul_pow]; linear_combination -(w^p)*ul
    _ ≤ (y/2)*(r*(y/2))^p := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h₂.le p) (by positivity)
    _ = r^p*(y/2)^(p+1) := by rw [mul_pow,pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) z _) (by positivity)

theorem largest (t : ℝ) (hp : 0 < p) (hd : 0 < d) (hr : 0 < r) (hy : 0 < y) :
    ∃ s w, Full p t d r s w ∧ s ≤ y ∧ y < s+w := by
  classical
  have ok := tiny_patch t hp hd hr hy
  let n := Nat.find ok
  let w := d*(1/2)^n
  obtain ⟨s,h,sy,ys⟩ := Nat.find_spec ok
  change Patch p t d r s w at h
  change y < s+w at ys
  refine ⟨s,w,⟨h,?_⟩,sy,ys⟩
  intro a v f j k
  by_contra! bad
  have z := coarse_room h.loc f.loc (nested h.depth f.depth bad.le hd) h.size.2.1 k
  obtain ⟨m,u⟩ := f.depth
  have mn : n ≤ m := Nat.find_min' ok (m:=m) (by rw [← u]; exact ⟨a,f,j.trans sy,ys.trans_le z⟩)
  have upper : v ≤ w := u.trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) mn) hd.le)
  exact bad.not_ge upper

theorem promote (hp : 0 < p) (hd : 0 < d) (hr : 0 < r) (h : Patch p t d r s w) :
    ∃ a v, Full p t d r a v ∧ a ≤ s ∧ s+w ≤ a+v := by
  obtain ⟨a,v,f,g,k⟩ := largest t hp hd hr h.size.1
  have wv : w ≤ v := by
    by_contra! e
    have u := mult_trans (nested f.depth h.depth e.le hd) h.loc
    have q := coarse_room (show aligned t s v from u) f.loc
      ⟨1,by simp⟩ f.size.2.1 k
    have w0 := h.size.2.1
    exact e.not_ge (f.maximal s w h (by linarith) (by linarith))
  exact ⟨a,v,f,g,coarse_room h.loc f.loc (nested h.depth f.depth wv hd) h.size.2.1 k⟩

end Marginal
#print axioms Marginal.shrink_period
#print axioms Marginal.nested
#print axioms Marginal.mult_trans
#print axioms Marginal.coarse_room
#print axioms Marginal.alignment_exists
#print axioms Marginal.cyclic_shift
#print axioms Marginal.tiny_patch
#print axioms Marginal.largest
#print axioms Marginal.promote
