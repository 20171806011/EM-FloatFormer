import Packing
noncomputable section
namespace Reference

variable {K : ℕ} {M P : Type} {C : Machine M P} {ε w ρ : ℝ} {k l : Fin K}
variable {a b : Word} {r : Bool}

def Separated (w : ℝ) (K : ℕ) (ρ : ℝ) :=
  ∀ k l : Fin K, k ≠ l → ρ ≤ |frac w k.val - frac w l.val|

theorem line_sep (s : Separated w K ρ) (u : lane w k = lane w l) (v : k ≠ l) (r : Bool) :
    ρ ≤ |line w k r - line w l r| := by
  have x := s k l v
  unfold line
  rw [same_base u]
  cases r
  · change ρ ≤ |cut w k.val _ - cut w l.val _|
    rw [show cut w k.val (base w l).val - cut w l.val (base w l).val =
      -(frac w k.val - frac w l.val) by unfold cut; ring,abs_neg]
    exact x
  change ρ ≤ |1-cut w k.val _ - (1-cut w l.val _)|
  rw [show 1-cut w k.val (base w l).val - (1-cut w l.val (base w l).val) =
    frac w k.val - frac w l.val by unfold cut; ring]
  exact x

theorem two_sides (h : Cal w) (ok : Works C w ε) (e : 0 ≤ ε) (p : 0 < ρ)
    (small : 2048*K*ε < ρ) (u : Near w ρ k r a) (v : Near w ρ l r b)
    (eq : tag C a = tag C b) (t : ρ ≤ line w l r - line w k r) : False := by
  obtain ⟨z,D,d,f,g⟩ := realized_cut h l (base w l) r
  have x (y : XY) : D*(readAt w (drive y z) r-1/3) = coordinate w r y - line w l r := g y
  have y := mul_le_mul_of_nonneg_right f e
  refine suffix_force C ok (j:=false) (r:=r) (v:=z) eq ?_ ?_ e
  · change _ < 1/3
    apply lt_of_mul_lt_mul_left _ d.le
    linarith only [p,u.2,t,x (state a),small,y]
  change 1/3+8*ε < _
  apply lt_of_mul_lt_mul_left _ d.le
  linarith only [v.1,x (state b),small,y]

theorem same_index (h : Cal w) (ok : Works C w ε) (e : 0 ≤ ε) (p : 0 < ρ)
    (small : 2048*K*ε < ρ) (s : Separated w K ρ)
    (u : Near w ρ k r a) (v : Near w ρ l r b)
    (eq : tag C a = tag C b) (bins : lane w k = lane w l) : k=l := by
  by_contra z
  rcases le_abs.mp (line_sep s bins z r) with q|q
  · exact two_sides h ok e p small v u eq.symm q
  exact two_sides h ok e p small u v eq (by linarith)

theorem packing_bound [Fintype M] (h : Cal w) (ok : Works C w ε) (e : 0 ≤ ε)
    (p : 0 < ρ) (q : ρ ≤ 1/32) (small : 2048*K*ε < ρ) (s : Separated w K ρ) :
    K^2 ≤ 256*Fintype.card M := by
  choose a z using place (K:=K) h p q
  let f : Fin K × Fin K → Fin 16 × Fin 16 × M :=
    fun x => (lane w x.1,lane w x.2,tag C (a x.1 x.2))
  have g : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨l,t⟩ eq
    simp only [f,Prod.mk.injEq] at eq
    exact Prod.ext (same_index h ok e p small s (z i j).1 (z l t).1 eq.2.2 eq.1)
      (same_index h ok e p small s (z i j).2 (z l t).2 eq.2.2 eq.2.1)
  have v := Fintype.card_le_of_injective _ g
  simpa only [Fintype.card_prod,Fintype.card_fin,pow_two,← mul_assoc,show 16*16=256 by rfl] using v

end Reference

#print axioms Reference.line_sep
#print axioms Reference.two_sides
#print axioms Reference.same_index
#print axioms Reference.packing_bound
