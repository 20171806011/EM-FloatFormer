import Marginals
noncomputable section
namespace Recovery

variable {H G I M : Type}


structure Codes (G : Type) where
  key : G → ℝ
  safe : ∀ x, -1 ≤ key x ∧ key x ≤ 1
  inj : Function.Injective key

def finite_codes (d : ℕ) : Codes (Fin d) where
  key i := (i.val : ℝ)/(d+1)
  safe i := by
    have f : (i.val:ℝ) < d := by exact_mod_cast i.isLt
    exact ⟨le_trans (by norm_num : (-1:ℝ) ≤ 0) (by positivity),
      (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  inj := by
    intro i j p
    have e : (i.val:ℝ)=j.val := (div_left_inj₀ (by positivity : (d:ℝ)+1≠0)).mp p
    exact Fin.ext (by exact_mod_cast e)

variable [Fintype I] [DecidableEq I] [Nonempty I]
variable (c : Codes G) (g : H → G) (f : H → I) {b : ℕ} (hb : 0 < b)

def archive : Plant H (ProofRule I) :=
  ⟨fun h => c.key (g h),fun _ => c.safe _,fun h => passes b (f h),
    fun _ => rule_exists hb _⟩

theorem plain_proof : sealed b f (short (archive c g f hb)) :=
  ⟨fun _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩

theorem live_proof : sealed b f (long (archive c g f hb)) :=
  ⟨fun _ _ => Iff.rfl,fun _ _ => ⟨fun _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩⟩

variable [Fintype H] [DecidableEq M]

theorem exact_before (E : H → M) :
    works E (short (archive c g f hb)) ↔ ∀ m, (omitted f E m).card ≤ b := by
  have z (h k : H) : label h (short (archive c g f hb))=label k (short (archive c g f hb)) ↔
      (fun _ : H => ()) h=(fun _ : H => ()) k :=
    ⟨fun _ => rfl,fun _ => before_ref _ _ _⟩
  rw [aligned (g:=fun _ : H => ()) (plain_proof c g f hb) z E,fits]
  exact ⟨And.right,fun e => ⟨fun _ _ _ => rfl,e⟩⟩

theorem exact_after (E : H → M) :
    works E (long (archive c g f hb)) ↔ fits b f g E := by
  apply aligned (live_proof c g f hb)
  intro h k
  rw [after_ref]
  exact ⟨fun p => c.inj p,fun e => congrArg c.key e⟩

end Recovery

#print axioms Recovery.plain_proof
#print axioms Recovery.live_proof
#print axioms Recovery.exact_before
#print axioms Recovery.exact_after
