import CoinPack
import CoinFrontier

noncomputable section
namespace Needle

variable {S : Type} {T t : ℕ} {ε : ℝ}

/-- One realization simultaneously uses the fewest reachable names at
every cut. Natural numbers are raw labels, not unmetered extra storage. -/
def ports (T : ℕ) : Device ℕ where
  start := pack 0 T 0
  write t i b := pass t (T-t) i [b]
  read t i := display (T-t) (2*(unpack t (T-t) i : ℤ)-t)
  valid _ _ := display_ok _ _

theorem port_state (x : Word) (u : x.length ≤ T) :
    state (ports T) x = pack x.length (T-x.length) (heads x) := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x b ih =>
    rw [List.length_append] at u
    rw [one_write,ih (by omega)]
    change pass _ _ _ _ = _
    rw [pass_correct (heads_le x) _ (by omega),List.length_append,heads_append,Nat.sub_sub]

theorem port_uniform (T : ℕ) : Uniform (ports T) truth T (1/16) := by
  intro x l
  rw [out,port_state x l]
  let r := T-x.length
  change |display r (2*(unpack x.length r (pack x.length r (heads x)) : ℤ)-x.length)
    - curve (score x)| ≤ _
  rw [← display_clip,pack_preserves (heads_le x),display_clip]
  exact display_near r (score x)

/-- Any implementation's label has to determine this one on reachable inputs. -/
theorem port_factor {D : Device S} (p : Uniform D truth T ε)
    (a : 1/16 ≤ ε) (b : ε < 1/10) (c : t ≤ T) :
    ∃ decode : S → Fin (needed t (T-t)), ∀ x : Word, x.length = t →
      (decode (state D x)).val = pack t (T-t) (heads x) := by
  classical
  let K (s : S) := ∃ x : Word, x.length = t ∧ state D x = s
  let name (x : Word) : Fin (needed t (T-t)) := ⟨_,pack_lt t (T-t) (heads x)⟩
  let decode (s : S) := if d : K s then name d.choose else name []
  refine ⟨decode,?_⟩
  intro x h
  have d : K (state D x) := ⟨x,h,rfl⟩
  rw [show decode (state D x) = name d.choose from dite_eq_left d]
  obtain ⟨l,v⟩ := d.choose_spec
  have e : clip (T-t) (score d.choose) = clip (T-t) (score x) :=
    (port_exact a b (l.trans h.symm)).mp fun z q =>
      continuation_test p (l.trans h.symm) v z (by omega)
  rw [score,score,l,h] at e
  exact (pack_equiv ((heads_le _).trans l.le) ((heads_le x).trans h.le)).mpr e

def FitsSchedule (D : Device ℕ) (T : ℕ) (slots : ℕ → ℕ) :=
  ∀ x : Word, x.length ≤ T → state D x < slots x.length

theorem cut_necessary {D : Device ℕ} {slots : ℕ → ℕ}
    (p : Uniform D truth T ε) (h : FitsSchedule D T slots)
    (a : 1/16 ≤ ε) (b : ε < 1/10) (c : t ≤ T) :
    needed t (T-t) ≤ slots t := by
  obtain ⟨f,g⟩ := port_factor p a b c
  let z (i : Fin (needed t (T-t))) := row t (unpack t (T-t) i.val)
  have l (i : Fin (needed t (T-t))) : (z i).length = t :=
    row_length (pack_inverse i.isLt).1
  have m (i : Fin (needed t (T-t))) : state D (z i) < slots t := by
    simpa only [l] using h (z i) ((l i).le.trans c)
  let j (i : Fin (needed t (T-t))) : Fin (slots t) := ⟨_,m i⟩
  have undo (i : Fin (needed t (T-t))) : f (j i).val = i := by
    apply Fin.ext
    change (f (state D (z i))).val = _
    rw [g _ (l i)]
    simp only [z,row,heads_append,repeated,bit,ite_true,Bool.false_eq_true,ite_false,
      mul_zero,mul_one,add_zero]
    exact (pack_inverse i.isLt).2
  have inj : Function.Injective j := by
    intro i k e
    rw [← undo i,← undo k,e]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective j inj

/-- No rectangularity assumption is needed here. This product of sharp
per-cut constraints is attained by the single public-clock writer above. -/
theorem schedule_exact (slots : ℕ → ℕ) (T : ℕ) (a : 1/16 ≤ ε) (b : ε < 1/10) :
    (∃ D : Device ℕ, FitsSchedule D T slots ∧ Uniform D truth T ε) ↔
    ∀ t ≤ T, needed t (T-t) ≤ slots t := by
  constructor
  · rintro ⟨D,h,p⟩ t u
    exact cut_necessary p h a b u
  intro h
  refine ⟨ports T,?_,relax (port_uniform T) a⟩
  intro x u
  rw [port_state x u]
  exact (pack_lt _ _ _).trans_le (h _ u)

theorem exact_peak (T : ℕ) : (∀ t ≤ T, needed t (T-t) ≤ width T) ∧
    ∃ t ≤ T, needed t (T-t) = width T := by
  refine ⟨peak T,?_⟩
  by_cases e : T = 0
  · subst T;exact ⟨0,le_rfl,rfl⟩
  refine ⟨T/2+1,by omega,?_⟩
  rw [cut_formula,width,ite_eq_right e]
  omega

end Needle

#print axioms Needle.port_state
#print axioms Needle.port_uniform
#print axioms Needle.port_factor
#print axioms Needle.cut_necessary
#print axioms Needle.schedule_exact
#print axioms Needle.exact_peak
