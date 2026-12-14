import Std
/- Observable mass and its paid-spend moment. No latent belief vector
   is supplied to the running label updater. -/
namespace CausalAtlas
set_option maxHeartbeats 1800000
abbrev Vec (I : Type) := I → Rat

variable {I : Type}

def mix (w : Rat) (p q : Vec I) : Vec I := fun i => w*p i+(1-w)*q i

def scale (a : Rat) (x : Vec I) : Vec I := fun i => a*x i

def nonzeroImage (mass : I) (x : Vec I) : Vec I := scale (x mass)⁻¹ x

def MixClosed (D : Vec I → Prop) :=
  ∀ p q, D p → D q → ∀ w : Rat, 0≤w → w≤1 → D (mix w p q)

theorem weighted_mass (a b w : Rat) (ha : 0≤a) (hb : 0≤b)
    (h : 0≤w) (h' : w≤1) :
    0≤w*a ∧ 0≤(1-w)*b ∧ 0≤w*a+(1-w)*b := by
  have h1 := Rat.mul_nonneg h ha
  have h2 := Rat.mul_nonneg (show 0≤1-w by grind) hb
  exact ⟨h1,h2,by grind⟩

theorem normalized_mix (m : I) (p q : Vec I) (w : Rat)
    (hp : p m≠0) (hq : q m≠0) (h : (mix w p q) m≠0) :
    nonzeroImage m (mix w p q) =
      mix (w*p m*((mix w p q) m)⁻¹) (nonzeroImage m p) (nonzeroImage m q) := by
  have a := Rat.mul_inv_cancel (p m) hp
  have b := Rat.mul_inv_cancel (q m) hq
  have c := Rat.mul_inv_cancel ((mix w p q) m) h
  funext i
  simp only [mix,scale,nonzeroImage] at *
  grind

theorem normalized_weight_range (m : I) (p q : Vec I) (w : Rat)
    (hp : 0≤p m) (hq : 0≤q m) (hw : 0≤w ∧ w≤1) (h : 0<(mix w p q) m) :
    0≤w*p m*((mix w p q) m)⁻¹ ∧ w*p m*((mix w p q) m)⁻¹≤1 := by
  have ha := weighted_mass (p m) (q m) w hp hq hw.1 hw.2
  have hb := (Rat.inv_pos (a:=(mix w p q) m)).mpr h
  have hh := Rat.mul_inv_cancel ((mix w p q) m) (by grind)
  have hm : w*p m≤(mix w p q) m := by unfold mix;grind
  have ht := Rat.mul_le_mul_of_nonneg_right hm (show 0≤((mix w p q) m)⁻¹ by grind)
  have hn := Rat.mul_nonneg ha.1 (show 0≤((mix w p q) m)⁻¹ by grind)
  grind

theorem projective_pair (m : I) (p q : Vec I) (D : Vec I → Prop) (w : Rat)
    (hd : MixClosed D) (hp : 0<p m) (hq : 0<q m)
    (a : D (nonzeroImage m p)) (b : D (nonzeroImage m q))
    (w0 : 0≤w) (w1 : w≤1) (hm : 0<(mix w p q) m) :
    D (nonzeroImage m (mix w p q)) := by
  rw [normalized_mix _ _ _ _ (by grind) (by grind) (by grind)]
  have he := normalized_weight_range m p q w (by grind) (by grind) ⟨w0,w1⟩ hm
  exact hd _ _ a b _ he.1 he.2

theorem zero_ray_left (m : I) (p q : Vec I) (w : Rat)
    (hp : ∀ i, p i=0) (hm : (mix w p q) m≠0) :
    nonzeroImage m (mix w p q) = nonzeroImage m q := by
  have hq : q m≠0 := by
    intro h
    exact hm (by unfold mix;rw [hp,h];grind)
  have b := Rat.mul_inv_cancel (q m) hq
  have c := Rat.mul_inv_cancel ((mix w p q) m) hm
  funext i
  simp only [mix,scale,nonzeroImage,hp] at *
  grind

def lift (A : Vec I → Vec I) (cost : Rat) (z : Vec I × Vec I) : Vec I × Vec I :=
  (A z.1,fun i => A z.2 i+cost*A z.1 i)

theorem lift_charged (A : Vec I → Vec I) (c s : Rat) (p : Vec I)
    (linear : A (scale s p)=scale s (A p)) :
    lift A c (p,scale s p)=(A p,scale (s+c) (A p)) := by
  unfold lift
  simp only [linear,scale]
  congr 1
  funext i
  simp only [scale]
  grind

theorem normalization_charged (m : I) (p : Vec I) (s : Rat) :
    scale (p m)⁻¹ (scale s p)=scale s (nonzeroImage m p) := by
  funext i
  simp only [scale,nonzeroImage]
  grind

theorem mean_cost (m : I) (p : Vec I) (s : Rat) (h : p m=1) :
    scale s p m=s := by unfold scale;rw [h];grind

variable {L A E : Type}

inductive RealRun (B : L → Vec I → Prop) (step : A → E → Vec I → Vec I)
    (choose : L → A) (advance : L → E → L) : L → Vec I → List E → Prop
  | idle {i r} : B i r → RealRun B step choose advance i r []
  | append {i r} {e : E} {tail} :
      B i r → RealRun B step choose advance
           (advance i e) (step (choose i) e r) tail →
      RealRun B step choose advance i r (e::tail)

theorem realization (B : L → Vec I → Prop) (step : A → E → Vec I → Vec I)
    (choose : L → A) (advance : L → E → L)
    (h : ∀ i r e, B i r → B (advance i e) (step (choose i) e r)) :
    ∀ (hist : List E) i r, B i r → RealRun B step choose advance i r hist := by
  intro hist
  induction hist with
  | nil => intro i r hv;exact RealRun.idle hv
  | cons e hist ih =>
    intro i r hv
    exact RealRun.append hv (ih _ _ (h i r e hv))

end CausalAtlas
