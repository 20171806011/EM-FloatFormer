import Peel
noncomputable section
namespace Transcript

-- An arbitrary path records (question, action, public sign) at each step.
inductive Trace : ℕ → Type
  | nil : Trace 0
  | cons {n : ℕ} (q a z : Bool) (tail : Trace n) : Trace (n+1)

def blank : (n : ℕ) → Trace n
  | 0 => .nil
  | n+1 => .cons false false false (blank n)

variable {Ω : Type} {n : ℕ}

def members : {n : ℕ} → Finset Ω → Plan Ω n → Trace n → Finset Ω
  | 0,t,.done,.nil => t
  | _+1,t,.act f k,.cons q a z tail => members (cut t (f q) a) (k q a z) tail

variable (w : Ω → ℝ) (s : Finset Ω) (P : Plan Ω n)

theorem every_cell (h : balanced w s P) (d : Trace n) :
    mass w (members s P d) * 2^n = mass w s := by
  induction P generalizing s with
  | done => cases d; simp [members]
  | act f k ih =>
    cases d with
    | cons q a z tail =>
      rw [balanced] at h
      rw [members,pow_succ,← mul_assoc,ih q a z _ ((h q).2 a z) tail,halves _ _ _ (h q).1]

theorem uniform_mass (t : Finset Ω) :
    mass (fun _ => 1) t=t.card := by simp [mass]

theorem uniform_need (h : holds (fun _ => 1) s P) : 2^n ∣ s.card := by
  have b := every_cell _ _ _ ((fair_iff _ _ _).mp h) (blank n)
  rw [uniform_mass,uniform_mass,mul_comm] at b
  exact ⟨(members s P (blank n)).card,by exact_mod_cast b.symm⟩

theorem split_set (m : ℕ) (h : s.card=2*m) : ∃ g : Ω → Bool,
    bias (fun _ => 1) s g=0 ∧ ∀ a, (cut s g a).card=m := by
  classical
  obtain ⟨t,sub,ct⟩ := Finset.exists_subset_card_eq (s:=s) (n:=m) (by omega)
  let g := fun i => decide (i∈t)
  have y : cut s g true=t := by
    simp [cut,g,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sub]
  have b := split_mass (fun _ => 1) s g
  rw [uniform_mass,uniform_mass,uniform_mass,y,ct,h] at b
  have u : (cut s g false).card=m := by
    have q : m + (cut s g false).card=2*m := by exact_mod_cast b
    omega
  refine ⟨g,?_,?_⟩
  · rw [bias,uniform_mass,uniform_mass,y,ct,u,sub_self]
  intro a
  cases a
  · exact u
  rw [y,ct]

theorem uniform_make (h : 2^n ∣ s.card) :
    ∃ Q : Plan Ω n, balanced (fun _ => 1) s Q := by
  induction n generalizing s with
  | zero => exact ⟨.done,trivial⟩
  | succ n ih =>
    obtain ⟨l,hl⟩ := h
    rw [pow_succ] at hl
    obtain ⟨g,v,c⟩ := split_set s (2^n*l) (by rw [hl];ring)
    have pick (a : Bool) : ∃ Q : Plan Ω n, balanced (fun _ => 1) (cut s g a) Q :=
      ih (cut s g a) ⟨l,c a⟩
    refine ⟨.act (fun _ => g) (fun _ a _ => Classical.choose (pick a)),?_⟩
    rw [balanced]
    exact fun _ => ⟨v,fun a _ => Classical.choose_spec (pick a)⟩

theorem uniform_iff (t : ℕ) :
    (∃ Q : Plan Ω t, holds (fun _ => 1) s Q) ↔ 2^t ∣ s.card := by
  constructor
  · rintro ⟨Q,h⟩
    exact uniform_need _ Q h
  intro h
  obtain ⟨Q,b⟩ := uniform_make _ h
  exact ⟨Q,(fair_iff _ _ _).mpr b⟩

theorem fair_bits (p t : ℕ) :
    (∃ Q : Plan (Fin (2^p)) t, holds (fun _ => 1) Finset.univ Q) ↔ t ≤ p := by
  rw [uniform_iff,Finset.card_univ,Fintype.card_fin,Nat.pow_dvd_pow_iff_le_right (by decide)]

end Transcript
end

#print axioms Transcript.every_cell
#print axioms Transcript.uniform_mass
#print axioms Transcript.uniform_need
#print axioms Transcript.split_set
#print axioms Transcript.uniform_make
#print axioms Transcript.uniform_iff
#print axioms Transcript.fair_bits
