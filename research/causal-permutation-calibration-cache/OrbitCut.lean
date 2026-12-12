import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sets
open Finset
noncomputable section
namespace Cal
open scoped Classical

abbrev Plan (F R : Type) : ℕ → Type := Nat.rec R (fun _ X => F × (F → X))

section Paths
variable {F R : Type}

def run (o : F → F) : (n : ℕ) → Plan F R n → R
  | 0, p => p
  | n+1, p => run o n (p.2 (o p.1))

def trace (o : F → F) : (n : ℕ) → Plan F R n → List F
  | 0, _ => []
  | n+1, p => p.1 :: trace o n (p.2 (o p.1))

theorem trace_length (o : F → F) (n : ℕ) (p : Plan F R n) :
    (trace o n p).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [trace,List.length_cons,ih]

theorem same_path (o o' : F → F) (n : ℕ) (p : Plan F R n)
    (h : ∀ s ∈ trace o n p, o' s = o s) : run o' n p = run o n p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [trace] at h
    rw [run, run, h _ (List.mem_cons_self)]
    exact ih _ (fun s hs => h s (List.mem_cons_of_mem _ hs))
end Paths

section Group
variable {F A T K G : Type} [Group G] [MulAction G F] [MulAction G A]

def Covers (G : Type) [Group G] [MulAction G F] [MulAction G A]
    (S : List F) (a : A) : Prop :=
  ∀ g : G, (∀ s ∈ S, g • s = s) → g • a = a

def responses (g : G) (S : List F) := S.map (fun s => g • s)

theorem relative_iff (S : List F) (a : A) :
    Covers G S a ↔ ∀ g h : G, responses g S = responses h S → g • a = h • a := by
  constructor
  · intro H g h he
    have hf : ∀ s ∈ S, (h⁻¹ * g) • s = s := by
      intro s hs
      rw [mul_smul,inv_smul_eq_iff]
      exact List.map_inj_left.mp he s hs
    have ha := H (h⁻¹ * g) hf
    rwa [mul_smul,inv_smul_eq_iff] at ha
  · intro H g hg
    simpa using H g 1 (List.map_inj_left.mpr fun s hs => by simpa using hg s hs)

/-- A common adaptive pre-tree and all its late adaptive trees have an
identity transcript giving a single fixed pre-list and one list per task. -/
theorem freeze_paths (a : T → A) (d q : ℕ) (pre : Plan F K d)
    (post : K → T → Plan F A q)
    (good : ∀ (g : G) (t : T), run (g • ·) q (post (run (g • ·) d pre) t) = g • a t) :
    ∃ S : List F, ∃ U : T → List F, S.length = d ∧
      ∀ t, (U t).length = q ∧ Covers G (S ++ U t) (a t) := by
  let k := run (id : F → F) d pre
  refine ⟨trace id d pre, fun t => trace id q (post k t), trace_length _ _ _, ?_⟩
  intro t
  refine ⟨trace_length _ _ _, ?_⟩
  intro g hg
  have hp : run (g • ·) d pre = k := same_path id (g • ·) d pre
    (fun s hs => hg s (List.mem_append_left _ hs))
  have hq := same_path id (g • ·) q (post k t)
    (fun s hs => hg s (List.mem_append_right _ hs))
  have h1 : (fun s : F => (1 : G) • s) = id := funext fun _ => one_smul _ _
  have base := good 1 t
  rw [h1,one_smul] at base
  rw [← good g t,hp,hq]
  exact base

theorem reuse_transcripts (a : T → A) (S : List F) (U : T → List F)
    (h : ∀ t, Covers G (S ++ U t) (a t)) :
    ∃ D : T → List F → List F → A,
      ∀ (g : G) (t : T), D t (responses g S) (responses g (U t)) = g • a t := by
  let fit (t : T) (u v : List F) (g : G) := responses g (S ++ U t) = u ++ v
  let chooseG (t : T) (u v : List F) :=
    if he : ∃ g, fit t u v g then Classical.choose he else (1 : G)
  refine ⟨fun t u v => chooseG t u v • a t, ?_⟩
  intro g t
  have hg : fit t (responses g S) (responses g (U t)) g := by simp [fit,responses]
  have hc : fit t (responses g S) (responses g (U t))
      (chooseG t (responses g S) (responses g (U t))) := by
    unfold chooseG
    split
    · exact Classical.choose_spec _
    · rename_i hh; exact False.elim (hh ⟨g,hg⟩)
  exact (relative_iff _ _).mp (h t) _ g (hc.trans hg.symm)

omit [MulAction G F] in
theorem task_quotient [Fintype G] [Fintype K]
    (a : T → A) (e : G → K) (D : K → T → A)
    (good : ∀ g t, D (e g) t = g • a t) :
    #(univ.image (fun g : G => fun t => g • a t)) ≤ Fintype.card K := by
  apply le_trans _ (show #(univ.image D) ≤ Fintype.card K from card_image_le.trans card_univ.le)
  apply card_le_card
  intro v hv
  obtain ⟨g,_,rfl⟩ := mem_image.mp hv
  exact mem_image.mpr ⟨e g,mem_univ _,funext (good g)⟩

end Group
end Cal

#print axioms Cal.trace_length
#print axioms Cal.same_path
#print axioms Cal.relative_iff
#print axioms Cal.freeze_paths
#print axioms Cal.reuse_transcripts
#print axioms Cal.task_quotient
