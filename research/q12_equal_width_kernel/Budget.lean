import Classify

namespace Q12WidthKernel
open Finset
variable {V : Type*} [DecidableEq V]

def buildAffine (g : V → Bit) (t : Bit) : Sym2 V → Bit :=
  Sym2.lift ⟨fun x y => if x=y then 0 else g x+g y+t,by
    intro x y
    by_cases z : x=y
    · subst y; simp
    · simp [z,Ne.symm z,add_comm (g x) (g y)]⟩

theorem buildAffine_diag (g : V → Bit) (t : Bit) : NoLoops (buildAffine g t) := by
  intro x
  change (if x=x then 0 else g x+g x+t)=0
  simp

theorem buildAffine_matches (g : V → Bit) (t : Bit) : AffineCut (buildAffine g t) g t := by
  intro x y n
  change (if x=y then 0 else g x+g y+t)=_
  simp [n]

theorem affine_adds (g h : V → Bit) (t s : Bit) :
    buildAffine (g+h) (t+s) = buildAffine g t + buildAffine h s := by
  funext e
  induction e using Sym2.ind with
  | _ x y =>
    by_cases d : x=y
    · subst y
      change edge (buildAffine (g+h) (t+s)) x x =
        edge (buildAffine g t) x x + edge (buildAffine h s) x x
      rw [buildAffine_diag,buildAffine_diag,buildAffine_diag,zero_add]
    · change edge (buildAffine (g+h) (t+s)) x y =
        edge (buildAffine g t) x y + edge (buildAffine h s) x y
      rw [buildAffine_matches _ _ _ _ d,buildAffine_matches _ _ _ _ d,buildAffine_matches _ _ _ _ d]
      simp only [Pi.add_apply]
      ring

omit [DecidableEq V] in
theorem normalize_label_at_anchor (B : Sym2 V → Bit) (g : V → Bit) (t : Bit) (a : V)
    (H : AffineCut B g t) :
    AffineCut B (fun x => g x+g a) t ∧ (g a+g a=0) := by
  refine ⟨?_,bit_cancel (g a)⟩
  intro x y h
  rw [H _ _ h]
  calc
    _ = (g x+g y+t)+(g a+g a) := by rw [bit_cancel,add_zero]
    _ = _ := by ring

omit [DecidableEq V] in
theorem affine_triangle_exposes_constant (B : Sym2 V → Bit) (g : V → Bit) (t : Bit)
    (H : AffineCut B g t) (a b c : V) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    tri B a b c=t := by
  unfold tri
  rw [H _ _ ab,H _ _ ac,H _ _ bc]
  calc
    _ = (g a+g a)+(g b+g b)+(g c+g c)+(t+t)+t := by ring
    _ = _ := by simp [bit_cancel]

theorem anchored_parameters_no_alias (g h : V → Bit) (t s : Bit)
    (a b c : V) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (ga : g a=0) (ha : h a=0) (e : buildAffine g t=buildAffine h s) :
    g=h ∧ t=s := by
  have v : t=s := by
    calc
      _ = tri (buildAffine g t) a b c :=
        (affine_triangle_exposes_constant _ _ _ (buildAffine_matches _ _) _ _ _ ab ac bc).symm
      _ = tri (buildAffine h s) a b c := by rw [e]
      _ = _ := affine_triangle_exposes_constant _ _ _ (buildAffine_matches _ _) _ _ _ ab ac bc
  constructor
  · funext x
    by_cases x0 : x=a
    · subst x
      exact ga.trans ha.symm
    · have z : edge (buildAffine g t) a x=edge (buildAffine h s) a x := by rw [e]
      rw [buildAffine_matches _ _ _ _ (Ne.symm x0),
        buildAffine_matches _ _ _ _ (Ne.symm x0),ga,ha,zero_add,zero_add,v] at z
      exact add_right_cancel z
  · exact v

theorem width_four_residue (k : ℕ) (h : 0<k) :
    ((((k-1:ℕ):Bit)), (k.choose 2:Bit)) =
      if k%4=0 then (1,0) else if k%4=1 then (0,0) else if k%4=2 then (1,1) else (0,1) := by
  have E : (((k-1:ℕ):Bit))=((((k%4+1)%2):ℕ):Bit) := by
    rw [← ZMod.natCast_mod (k-1) 2]
    congr 1
    omega
  rw [E,choose_pair_mod_four]
  have R : k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
  rcases R with A|A|A|A <;> rw [A] <;> decide

theorem zero_path_requires_at_least_dimension (d r : ℕ) (A : (Fin d → Bit) → (Fin r → Bit))
    (hadd : ∀ x y, A (x+y)=A x + A y) (hcut : ∀ x, A x=0 → x=0) : d≤r := by
  have N : Function.Injective A := by
    intro x y hxy
    have H : A (x+y)=0 := by
      rw [hadd,hxy]
      funext i
      exact bit_cancel (A y i)
    have e := hcut (x+y) H
    funext i
    exact bit_eq_of_add_zero (congrFun e i)
  have f := Fintype.card_le_of_injective A N
  simp only [Fintype.card_pi_const,ZMod.card] at f
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp f

theorem k3_pair_basis_suffices [Fintype V] (B : Sym2 V → Bit)
    (hB : NoLoops B) (hN : 5≤Fintype.card V) (a b c : V)
    (ba : b≠a) (ca : c≠a) (bc : b≠c)
    (hK : Kernel B 3) (s : ∀ x : V, x≠a → edge B a x=0) : Flat B 0 := by
  have A := (odd_factor_width_kernel B hB 3 (by decide) hN a b c ba ca bc (by decide)).mp hK
  obtain ⟨g,t,h,p⟩ := A
  rw [show (((3:ℕ).choose 2:ℕ):Bit)=1 by decide,one_mul] at p
  rw [p] at h
  exact cut_star_kills B g h a s

theorem k4_one_pair_suffices [Fintype V] (B : Sym2 V → Bit)
    (hB : NoLoops B) (hN : 6≤Fintype.card V) (a b c : V)
    (ba : b≠a) (ca : c≠a) (bc : b≠c)
    (hK : Kernel B 4) (s : edge B a b=0) : Flat B 0 := by
  have A := (even_factor_width_kernel B hB 4 (by decide) hN a b c ba ca bc (by decide)).mp hK
  obtain ⟨t,h,_⟩ := A
  rw [h a b ba.symm] at s
  rwa [s] at h

theorem k5_pair_basis_suffices [Fintype V] (B : Sym2 V → Bit)
    (hB : NoLoops B) (hN : 7≤Fintype.card V) (a b c : V)
    (ba : b≠a) (ca : c≠a) (bc : b≠c)
    (hK : Kernel B 5) (s : ∀ x : V, x≠a → edge B a x=0) (z : edge B b c=0) : Flat B 0 := by
  have A := (odd_factor_width_kernel B hB 5 (by decide) hN a b c ba ca bc (by decide)).mp hK
  obtain ⟨g,t,h,_⟩ := A
  exact affine_star_nonstar_kills B g t h a b c ba ca bc s z

theorem k6_plate_already_complete [Fintype V] (B : Sym2 V → Bit)
    (hB : NoLoops B) (hN : 8≤Fintype.card V) (a b c : V)
    (ba : b≠a) (ca : c≠a) (bc : b≠c)
    (hK : Kernel B 6) : Flat B 0 := by
  have A := (even_factor_width_kernel B hB 6 (by decide) hN a b c ba ca bc (by decide)).mp hK
  obtain ⟨t,h,p⟩ := A
  rw [show (((6:ℕ).choose 2:ℕ):Bit)=1 by decide,one_mul] at p
  rwa [p] at h

def pivotIndicator (u : V) (x : V) : Bit := if x=u then 1 else 0

theorem hidden_pivot_gate (a : V) (S : Finset V) (h : S.card=3) :
    clique (buildAffine (pivotIndicator a) 0) S=0 := by
  rw [true_clique_weight _ (buildAffine_diag _ _) _ _ (buildAffine_matches _ _) S,h,
    show (((3-1:ℕ):Bit))=0 by decide,zero_mul,mul_zero,zero_add]

theorem targeted_pair_not_redundant (a b : V) (h : a≠b) :
    edge (buildAffine (pivotIndicator a) 0) a b=1 := by
  rw [buildAffine_matches _ _ _ _ h]
  simp [pivotIndicator,Ne.symm h]

#print axioms buildAffine_diag
#print axioms buildAffine_matches
#print axioms affine_adds
#print axioms normalize_label_at_anchor
#print axioms affine_triangle_exposes_constant
#print axioms anchored_parameters_no_alias
#print axioms width_four_residue
#print axioms zero_path_requires_at_least_dimension
#print axioms k3_pair_basis_suffices
#print axioms k4_one_pair_suffices
#print axioms k5_pair_basis_suffices
#print axioms k6_plate_already_complete
#print axioms hidden_pivot_gate
#print axioms targeted_pair_not_redundant
end Q12WidthKernel
