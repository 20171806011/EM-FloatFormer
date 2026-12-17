import TwoStreamUpper

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section FamilyCompiler

variable {x y a b t δ σ μ B : ℝ} {n i j k m p : ℕ} {e z : ℕ → ℝ} {G : Finset ℝ}
variable {f : ℝ → ℝ}
variable {J H I M K U : Type} [Fintype J] [Fintype H] [Fintype M] [Fintype K] [Fintype U]
variable {W : Action → Fog J H} {s : I → Bool} {g : ℝ → ℝ}
variable {u v : Fin (n-1) → ℝ} {a₀ : Facing J}

theorem streamed_upper (hw : linearAxis W f) (s : I → Bool) (hs : slopeCap (unitLine f) 4)
    (h : roomFor n k) (hm : initialNames n k≤Fintype.card M)
    (hk : n+1≤Fintype.card K) (hu : 2*(n+1)≤Fintype.card U) :
    fogFits true (W ∘ axisAt s) M K U (tubeCost f n (11*pix k^2)) := by
  have hn := h.1
  exact corridor_compiler hw s (by omega : 0<n) ⟨(pix_pos _).le,pix_zero k⟩
    hk hu (cut_synthesis (unitLine_dial hw) hs h hm)

def trueDepth (n c : ℕ) :=
  pix c≤stepSize n/100 ∧ 11*pix c^2≤seamNu n^2/(16*n*denom true n)

theorem depth_exists (hn : 2≤n) : ∃ c,trueDepth n c := by
  have hp := step_pos (show 0<n by omega)
  have hh := (nu_scale hn).1
  have hd := denom_pos true (show 0<n by omega)
  have ht : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  obtain ⟨c,hc⟩ := pick_depth (show 0<min (stepSize n/100)
    ((seamNu n^2/(16*n*denom true n))/11) by positivity)
  have he := lt_min_iff.mp hc
  refine ⟨c,he.1.le,?_⟩
  linarith only [he.2,mul_le_of_le_one_right (pix_pos c).le (pix_zero c)]

theorem rescale_tube {c : ℕ} (h : trueDepth n c) (k : ℕ) :
    11*pix (k+c)^2≤traceWidth n k^2/(16*n*denom true n) := by
  rw [pixel_product,traceWidth]
  apply le_trans (b:=pix k^2*(seamNu n^2/(16*n*denom true n)))
  · linarith only [mul_le_mul_of_nonneg_left h.2 (sq_nonneg (pix k))]
  exact le_of_eq (by ring)

theorem uniform_setting (hn : 2≤n) {c : ℕ} (h : trueDepth n c)
    (a : Facing J) (s : I → Bool) (he : inSettings u)
    (hm : initialNames n (k+c)≤Fintype.card M)
    (hk : n+1≤Fintype.card K) (hu : 2*(n+1)≤Fintype.card U) :
    settingFits hn a s M K U k u := by
  have hf := perturbed_dial hn he
  have hs : slopeCap (unitLine (light (perturbed n u))) 4 := by
    rw [light_decode hf]
    exact perturbed_slope hn he
  have hl : roomFor n (k+c) := ⟨hn,(pix_le (by omega : c≤k+c)).trans h.1⟩
  refine ⟨he,raise_risk (streamed_upper (light_linear hf a) s hs hl hm hk hu) ?_⟩
  exact mul_le_mul_of_nonneg_left (add_le_add_right (rescale_tube h k) _) (by positivity)

end FamilyCompiler

section ScaledBits

variable {x y a b t δ σ μ B : ℝ} {n i j k m p : ℕ} {e z : ℕ → ℝ} {G : Finset ℝ}
variable {f : ℝ → ℝ}

theorem square_pow (n : ℕ) : n^2≤2*2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rcases lt_or_ge n 3 with he|he
    · interval_cases n <;> decide
    rw [pow_succ 2 n]
    nlinarith only [ih,he]

theorem scaled_log (A q k c : ℕ) (hc : 0<c) :
    A*(Nat.log2 (q*k+c)+1)≤k+(c+(q+1)*A^2+A) := by
  let d := Nat.log2 (q*k+c)
  have hd : d^2≤2*(q*k+c) := (square_pow d).trans
    (Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega)))
  have hh : (d:ℝ)^2≤2*(q*k+c:ℝ) := by exact_mod_cast hd
  have he : (A:ℝ)*(d+1:ℝ)≤k+(c+(q+1:ℝ)*A^2+A:ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0<(q:ℝ)+1 by positivity)
    linarith only [hh,sq_nonneg ((d:ℝ)-(q+1:ℝ)*A),sq_nonneg (((q:ℝ)+1)*A),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) (Nat.cast_nonneg (α:=ℝ) q),
      Nat.cast_nonneg (α:=ℝ) k]
  exact_mod_cast he

theorem scaled_stream_loss (n a : ℕ) :
    ∃ J,∀ k,a*streamLoss n k≤2*k+J := by
  let q := streamSlope n
  let A := a*(2*(n-1))
  let L := 1+(q+1)*A^2+A
  let R := 2+(1+1)*(2*a)^2+2*a
  refine ⟨L+R+a*(2*freeCount n),fun k => ?_⟩
  have hl : A*(Nat.log2 (q*k+1)+1)≤k+L := scaled_log A q k 1 (by decide)
  have hr : 2*a*(Nat.log2 (k+2)+1)≤k+R := by
    simpa only [one_mul] using scaled_log (2*a) 1 k 2 (by decide)
  change a*((Nat.log2 (q*k+1)+1)*(2*(n-1))+2*freeCount n+
    2*(Nat.log2 (k+2)+1))≤_
  unfold A at hl
  linarith only [hl,hr]

theorem stream_from_below {R : ℝ} {w : ℕ → ℕ} (hr : R<streamSlope n)
    (h : ∀ k,streamSlope n*k<w k+streamLoss n k) :
    ∀ᶠ k : ℕ in atTop,R<perUnit w id k := by
  have hp := sub_pos.mpr hr
  obtain ⟨a,ha⟩ := exists_nat_gt (2/((streamSlope n:ℝ)-R))
  have ht := (div_lt_iff₀ hp).mp ha
  have hn : 0<a := by exact_mod_cast (show (0:ℝ)<a from lt_trans (by positivity) ha)
  let q := a*streamSlope n-2
  have hh : R<(q:ℝ)/a := by
    have he : (a:ℝ)*streamSlope n≤q+2 := by
      exact_mod_cast (show a*streamSlope n≤q+2 by unfold q;omega)
    apply (lt_div_iff₀ (by positivity : 0<(a:ℝ))).mpr
    linarith only [he,ht]
  obtain ⟨J,hJ⟩ := scaled_stream_loss n a
  refine rate_from_below (m:=w) (J:=J) terminal_grows hn hh (fun k => ?_)
  change q*k≤a*w k+J*1
  have hl := Nat.mul_le_mul_left a (h k).le
  rw [Nat.mul_add,←Nat.mul_assoc] at hl
  rw [show q=a*streamSlope n-2 from rfl,Nat.sub_mul]
  have he := hJ k
  omega

end ScaledBits

section FamilyLimit

variable {x y a b t δ σ μ B : ℝ} {n i j k m p : ℕ} {e z : ℕ → ℝ} {G : Finset ℝ}
variable {f : ℝ → ℝ}
variable {J H I M K U : Type} [Fintype J] [Fintype H] [Fintype M] [Fintype K] [Fintype U]
variable {W : Action → Fog J H} {s : I → Bool} {g : ℝ → ℝ}
variable {u v : Fin (n-1) → ℝ} {a₀ : Facing J}

def settingNames (hn : 2≤n) (a : Facing J) (s : I → Bool) (K U : Type)
    (u : Fin (n-1) → ℝ) (k : ℕ) :=
  sInf {m : ℕ | settingFits hn a s (Fin m) K U k u}

omit [Fintype K] [Fintype U] in
theorem price_at {hn : 2≤n} (h : settingFits hn a₀ s (Fin m) K U k u) :
    settingNames hn a₀ s K U u k≤m :=
  Nat.sInf_le (s:={a | settingFits hn a₀ s (Fin a) K U k u}) h

theorem price_supply (hn : 2≤n) (a : Facing J) (s : I → Bool) (he : inSettings u)
    (hk : n+1≤Fintype.card K) (hu : 2*(n+1)≤Fintype.card U) {c : ℕ} (hc : trueDepth n c)
    (k : ℕ) :
    settingFits hn a s (Fin (initialNames n (k+c))) K U k u :=
  uniform_setting hn hc a s he (Fintype.card_fin _).ge hk hu

theorem price_attains (hn : 2≤n) (a : Facing J) (s : I → Bool) (he : inSettings u)
    (hk : n+1≤Fintype.card K) (hu : 2*(n+1)≤Fintype.card U) (k : ℕ) :
    settingFits hn a s (Fin (settingNames hn a s K U u k)) K U k u := by
  obtain ⟨_,hc⟩ := depth_exists hn
  exact Nat.sInf_mem (s:={m : ℕ | settingFits hn a s (Fin m) K U k u})
    ⟨_,price_supply hn a s he hk hu hc k⟩

theorem uniform_names (hn : 2≤n) :
    ∃ B,∀ (a : Facing J) (s : I → Bool) (K U : Type) [Fintype K] [Fintype U],
      n+1≤Fintype.card K → 2*(n+1)≤Fintype.card U →
      ∀ u,inSettings u → ∀ k,settingNames hn a s K U u k≤streamSlope n*k+B := by
  obtain ⟨c,hc⟩ := depth_exists hn
  refine ⟨initialNames n c,fun a s K U _ _ hk hu u he k =>
    (price_at (price_supply hn a s he hk hu hc k)).trans ?_⟩
  unfold initialNames
  exact le_of_eq (by ring)

theorem setting_limit (hn : 2≤n) (a : Facing J) (hb : Function.Surjective s)
    (he : hardSettings n u)
    (hk : Fintype.card K=n+1) (hu : 2*(n+1)≤Fintype.card U) :
    Tendsto (perUnit (settingNames hn a s K U u) id) atTop (𝓝 (streamSlope n:ℝ)) := by
  rw [tendsto_order]
  constructor
  · intro r hr
    refine stream_from_below hr (fun k => ?_)
    have hh := fixed_bound he hb hk (price_attains hn a s he.1 hk.ge hu k)
    rwa [Fintype.card_fin] at hh
  intro r hr
  obtain ⟨B,hB⟩ := uniform_names (J:=J) (I:=I) hn
  exact rate_from_above (q:=streamSlope n) (J:=B) terminal_grows
    (by decide : 0<1) (by simpa using hr) (by simpa using hB a s K U hk.ge hu u he.1)

end FamilyLimit

end Feedback

#print axioms Feedback.streamed_upper
#print axioms Feedback.depth_exists
#print axioms Feedback.rescale_tube
#print axioms Feedback.uniform_setting
#print axioms Feedback.square_pow
#print axioms Feedback.scaled_log
#print axioms Feedback.scaled_stream_loss
#print axioms Feedback.stream_from_below
#print axioms Feedback.price_at
#print axioms Feedback.price_supply
#print axioms Feedback.price_attains
#print axioms Feedback.uniform_names
#print axioms Feedback.setting_limit
