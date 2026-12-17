import PivotExactCode
namespace Pivotal

theorem exact_lower {G : Game} {M : Nat} (e : Separated G) (r : Rich G)
    (c : Full G M) : 2^G.m*G.N≤M := by
  obtain ⟨P,f,a⟩ := c
  obtain ⟨idx,u⟩ := r
  apply factored_size (Nat.pow_pos (by decide)) (fun x w => P.tag x (idx x w))
  · intro x w l k;exact f _ _ l (u x w l k).1
  · intro x w y v hx hw hy hv z
    obtain ⟨p,b,h⟩ := u x w hx hw
    obtain ⟨p',b',h'⟩ := u y v hy hv
    change P.tag x (idx x w) = P.tag y (idx y v) at z
    constructor
    · apply e x y hx hy
      intro i l
      have m := implied_address G x _ i _ b (a x _ i hx p l).2
      rw [z] at m
      exact m.trans (implied_address G y _ i _ b' (a y _ i hy p' l).2).symm
    · apply word_decode hw hv
      intro i l
      have s := (a x _ i hx p l).1
      have t := (a y _ i hy p' l).1
      rw [z,baseline,h] at s
      rw [baseline,h'] at t
      exact s.symm.trans t

theorem exact_upper {G : Game} {M : Nat} (p : 0<G.N) (l : 2^G.m*G.N≤M) :
    Full G M := by
  refine ⟨writer G G.N,fun x h u v => Nat.lt_of_lt_of_le (writer_fits G p x h u v) l,?_⟩
  intro x h i u _ t
  have k : 0<2^G.m := Nat.pow_pos (by decide)
  constructor
  · simp only [writer,Nat.mul_add_mod,Nat.mod_mod]
    simp only [Nat.testBit_mod_two_pow,decide_eq_true t,Bool.true_and,baseline]
  · simp only [writer,changes,Nat.mul_add_div k,Nat.div_eq_of_lt (Nat.mod_lt _ k),
      Nat.add_zero,Nat.mod_eq_of_lt u,decide_true,Bool.true_and]

theorem exact_price {G : Game} {M : Nat}
    (p : 0<G.N) (e : Separated G) (r : Rich G) :
    Full G M ↔ 2^G.m*G.N≤M := ⟨exact_lower e r,exact_upper p⟩

theorem low_separated {G : Game} {d r : Nat} (p : 0<d) (e : G.N=d^r)
    (n : G.m+1=2^r) (k : 1<G.m) (rows : G.A=low d r) :
    Separated G := by
  intro x y a b u
  apply Decidable.byContradiction
  intro z
  have m := hit_witness G.m (G.A x) (G.A y) (Nat.le_refl _) u
  rw [rows] at m
  rw [e] at a b
  have h := two_rows p a b z
  rw [←n,hits,leading] at h
  unfold hits low at m;omega

theorem digits_inj {x y m d : Nat} (p : 0<d) (a : x<d^m) (b : y<d^m)
    (u : ∀ i, i<m → digit d x i=digit d y i) : x=y := by
  induction m generalizing x y with
  | zero => simp at a b;omega
  | succ m ih =>
    have h : x%d=y%d := u 0 (by omega)
    rw [Nat.pow_succ] at a b
    have l := ih ((Nat.div_lt_iff_lt_mul p).mpr a) ((Nat.div_lt_iff_lt_mul p).mpr b)
      (fun i t => u (i+1) (by omega))
    have k := Nat.mod_add_div x d
    rw [h,l,Nat.mod_add_div] at k;omega

theorem high_separated {G : Game} {d : Nat} (p : 0<d) (e : G.N=d^G.m)
    (rows : G.A=digit d) : Separated G := by
  unfold Separated
  rw [e,rows]
  intro x y a b u
  exact digits_inj p a b u

end Pivotal

#print axioms Pivotal.exact_lower
#print axioms Pivotal.exact_upper
#print axioms Pivotal.exact_price
#print axioms Pivotal.low_separated
#print axioms Pivotal.digits_inj
#print axioms Pivotal.high_separated
