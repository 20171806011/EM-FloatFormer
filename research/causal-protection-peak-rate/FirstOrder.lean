import PowerBands
namespace Reveal
variable {A T m c q : ℕ} {O : Type} [Fintype O]

/-- Relative error at most 1/q in integer units, with m=floor(log_A T). -/
def Within (q T m c : ℕ) :=
  q*T≤q*(m*c)+T ∧ q*(m*c)≤q*T+T

theorem squeeze_rate (qpos : 0<q) (many : 4*q≤m) (large : m*m≤T)
    (lo : T-2≤c*(m+2)) (hi : c≤roundRate T m) : Within q T m c := by
  have mpos : 0<m := by omega
  have a : m*c<T+m := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ hi).trans_lt (round_tight T mpos)
  have b : 2*m≤T := (Nat.mul_le_mul_right m (show 2≤m by omega)).trans large
  have bq : q*m≤T := (Nat.mul_le_mul_right m (show q≤m by omega)).trans large
  have cm : 4*(q*c)≤m*c := by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right c many
  have e : T≤m*c+2*c+2 := by rw [Nat.mul_add,Nat.mul_comm c m,Nat.mul_comm c 2] at lo;omega
  have l := Nat.mul_le_mul_left q e
  rw [Nat.mul_add,Nat.mul_add,show q*(2*c)=2*(q*c) by ring,Nat.mul_comm q 2] at l
  have u := Nat.mul_le_mul_left q a.le
  rw [Nat.mul_add] at u
  unfold Within
  constructor <;> omega

theorem fixed_alphabet_order (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (wide : 2≤Fintype.card O) (qpos : 0<q)
    (threshold : (Fintype.card O)^(4*q)≤T) :
    Within q T (Nat.log (Fintype.card O) T) (hardRate wide T) ∧
    Within q T (Nat.log (Fintype.card O) T) (softRate F wide T) := by
  have pos : 0<T := (pow_pos (show 0<Fintype.card O by omega) _).trans_le threshold
  have many := (Nat.le_log_iff_pow_le wide pos.ne').mpr threshold
  have band := log_band wide pos
  have large := (power_square wide (show 4≤Nat.log (Fintype.card O) T by omega)).trans band.1
  obtain ⟨a,b,d⟩ := both_bands F wide (by omega) band
  exact ⟨squeeze_rate qpos many large a (b.trans d),
    squeeze_rate qpos many large (a.trans (Nat.mul_le_mul_right _ b)) d⟩

theorem unit_binary (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    let wide : 2≤Fintype.card Bool := by decide
    172≤hardRate wide 2060 ∧ hardRate wide 2060≤softRate F wide 2060 ∧
    softRate F wide 2060≤188 := by
  have wide : 2≤Fintype.card Bool := by decide
  have lo := rate_lower (r:=12) wide (hard_attains wide 2060)
    (by decide) (by decide) (by decide)
  have hi := upper_band (m:=11) (T:=2060) F wide (by decide) (by decide)
  exact ⟨by omega,rate_order F wide 2060,hi.trans (by decide)⟩

theorem unit_last_twelve (V : Supply)
    (ok : HardSafe (flatSupply 1) V 2060 Bool) : V 2048+2058≤V 2060 := by
  exact address_obligation (n:=10) (k:=10) (p:=2048) (s:=2048)
    (by decide) ok (by decide) (by decide) (by decide) (by decide)

#print axioms squeeze_rate
#print axioms fixed_alphabet_order
#print axioms unit_binary
#print axioms unit_last_twelve
end Reveal
