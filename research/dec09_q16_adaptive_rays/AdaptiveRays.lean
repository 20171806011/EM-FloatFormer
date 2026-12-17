import Std

namespace AdaptiveRays

def invol : Nat → Nat
  | 2 => 3
  | 3 => 2
  | 4 => 5
  | 5 => 4
  | 6 => 7
  | 7 => 6
  | x => x

def pack (x y z : Nat) := 64*x+8*y+z

def signature (a b c : Nat) : List Nat :=
  let candidates := [a,invol a].flatMap (fun x =>
    [b,invol b].flatMap (fun y =>
      ([c,invol c].filter (fun z => x != y && x != z && y != z)).map
        (fun z => min (pack x y z) (pack (invol x) (invol y) (invol z)))))
  candidates.eraseDups

theorem three_disjoint_nonreal_pairs_leave_four :
    (signature 2 4 6).length = 4 := by decide

theorem real_output_and_two_pairs_leave_two :
    (signature 0 2 4).length = 2 := by decide

theorem repeated_pair_and_other_nonreal_leave_two :
    (signature 2 3 4).length = 2 := by decide

theorem repeated_pair_and_real_leave_one :
    (signature 2 3 0).length = 1 := by decide

theorem one_nonreal_and_two_reals_leave_one :
    (signature 2 0 1).length = 1 := by decide

theorem pool_bigger_than_blocks (bad pool : List Nat) (nd : pool.Nodup)
    (h : bad.length < pool.length) :
    ∃ x ∈ pool, x ∉ bad := by
  induction bad generalizing pool with
  | nil =>
    cases pool with
    | nil => simp at h
    | cons x p => exact ⟨x, by simp, by simp⟩
  | cons b bs ih =>
    have ndf := nd.erase b
    have hl := List.le_length_erase (a := b) (l := pool)
    have hz : bs.length < (pool.erase b).length := by
      simp only [List.length_cons] at h
      omega
    obtain ⟨x,hm,hn⟩ := ih (pool.erase b) ndf hz
    have hx := (List.Nodup.mem_erase_iff nd).mp hm
    exact ⟨x,hx.2, by simp [hx.1,hn]⟩

theorem at_most_six_blocks_leave_a_seventh (bad pool : List Nat) (nd : pool.Nodup)
    (bcap : bad.length ≤ 6) (pcap : 7 ≤ pool.length) :
    ∃ x ∈ pool, x ∉ bad :=
  pool_bigger_than_blocks bad pool nd (by omega)

theorem three_fixed_rays_force_diagonal_scalar (a b x y : Int)
    (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x*(b*y) = y*(a*x)) : a=b := by
  have heq : b*(x*y)=a*(x*y) := calc
    b*(x*y) = x*(b*y) := by ac_rfl
    _ = y*(a*x) := h
    _ = a*(x*y) := by ac_rfl
  have h0 : (a-b)*(x*y)=0 := by rw [Int.sub_mul,heq,Int.sub_self]
  have h1 : x*y≠0 := by
    intro z
    rcases Int.mul_eq_zero.mp z with z|z
    · exact hx z
    · exact hy z
  have h2 := (Int.mul_eq_zero.mp h0).resolve_right h1
  omega

def quad (a b c x : Int) : Int := a*x*x+b*x+c

theorem quadratic_difference_factor (a b c x y : Int) :
    quad a b c x - quad a b c y = (x-y)*(a*(x+y)+b) := by
  unfold quad
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.add_mul,
             Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem quadratic_three_distinct_affine_roots (a b c x y z : Int)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : quad a b c x = 0) (hy : quad a b c y = 0) (hz : quad a b c z = 0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have hxy : (x-y)*(a*(x+y)+b)=0 := by
    rw [← quadratic_difference_factor, hx, hy]; decide
  have hxz : (x-z)*(a*(x+z)+b)=0 := by
    rw [← quadratic_difference_factor, hx, hz]; decide
  have u := (Int.mul_eq_zero.mp hxy).resolve_left (by omega)
  have v := (Int.mul_eq_zero.mp hxz).resolve_left (by omega)
  have w : a*(y-z)=0 := by
    simp only [Int.mul_add] at u v
    rw [Int.mul_sub]
    omega
  have az := (Int.mul_eq_zero.mp w).resolve_right (by omega)
  simp [az] at u
  simp [az,u,quad] at hx
  exact ⟨az,u,hx⟩

theorem distinct_extra_collisions_impossible (a b c d e f x y z u v : Int)
    (hp : ¬(a=0 ∧ b=0 ∧ c=0)) (hq : ¬(d=0 ∧ e=0 ∧ f=0))
    (xy : x ≠ y) (xu : x ≠ u) (xv : x ≠ v) (yu : y ≠ u) (yv : y ≠ v)
    (zu : z ≠ u) (zv : z ≠ v) (uv : u ≠ v)
    (hx : quad a b c x = 0) (hy : quad a b c y = 0) (hz : quad d e f z = 0)
    (hu : quad a b c u = 0 ∨ quad d e f u = 0)
    (hv : quad a b c v = 0 ∨ quad d e f v = 0) : False := by
  rcases hu with uroot | uroot
  · exact hp (quadratic_three_distinct_affine_roots a b c x y u xy xu yu hx hy uroot)
  · rcases hv with vroot | vroot
    · exact hp (quadratic_three_distinct_affine_roots a b c x y v xy xv yv hx hy vroot)
    · exact hq (quadratic_three_distinct_affine_roots d e f z u v zu zv uv hz uroot vroot)

theorem radius_margin (p q e : Int) (h : p≤q) (he : 0≤e) :
    (∃ z : Int, p-e≤z ∧ z≤p+e ∧ q-e≤z ∧ z≤q+e) ↔ q-p≤e+e := by
  constructor
  · intro h; obtain ⟨z,ha,hb,hc,hd⟩ := h; omega
  · intro h; exact ⟨p+e,by omega,by omega,by omega,by omega⟩

end AdaptiveRays

#print axioms AdaptiveRays.three_disjoint_nonreal_pairs_leave_four
#print axioms AdaptiveRays.real_output_and_two_pairs_leave_two
#print axioms AdaptiveRays.repeated_pair_and_other_nonreal_leave_two
#print axioms AdaptiveRays.repeated_pair_and_real_leave_one
#print axioms AdaptiveRays.one_nonreal_and_two_reals_leave_one
#print axioms AdaptiveRays.pool_bigger_than_blocks
#print axioms AdaptiveRays.at_most_six_blocks_leave_a_seventh
#print axioms AdaptiveRays.three_fixed_rays_force_diagonal_scalar
#print axioms AdaptiveRays.quadratic_difference_factor
#print axioms AdaptiveRays.quadratic_three_distinct_affine_roots
#print axioms AdaptiveRays.distinct_extra_collisions_impossible
#print axioms AdaptiveRays.radius_margin
