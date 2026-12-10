import Germ
import Probe
set_option autoImplicit false
open AffineRadius Germ Probe
namespace Collision

def cutting {R A:Type} (label:A→Bool) : Tree (Sum R A) → Nat → Tree R
| .leaf c, _ => .leaf c
| .ask (.inr i) l r, d =>
    if label i then cutting label r d else cutting label l d
| .ask (.inl i) l r, d =>
    match d with
    | 0 => .leaf false
    | k+1 => .ask i (cutting label l k) (cutting label r k)

theorem cutting_depth {R A:Type} (label:A→Bool) (t:Tree (Sum R A)) (d:Nat) :
    depth (cutting label t d) ≤ d := by
  induction t generalizing d with
  | leaf b => simp [cutting,depth]
  | ask i l r il ir =>
    cases i with
    | inr a => cases h:label a <;> simp [cutting,h,il,ir]
    | inl u =>
      cases d with
      | zero => simp [cutting,depth]
      | succ k => simpa [cutting,depth] using Nat.max_le_of_le_of_le (il k) (ir k)

theorem cutting_correct {R A:Type} (label:A→Bool) (t:Tree (Sum R A)) (d:Nat)
    (bits:Sum R A→Bool) (matchLabel:∀ a, bits (.inr a)=label a)
    (enough:raws (trace t bits) ≤ d) :
    run (cutting label t d) (fun r => bits (.inl r)) = run t bits := by
  induction t generalizing d with
  | leaf b => rfl
  | ask i l r il ir =>
    cases i with
    | inr a =>
      have hm:=matchLabel a
      cases h:label a
      · rw [h] at hm
        simp [cutting,run,h,hm]
        exact il d (by simpa [trace,raws,hm] using enough)
      · rw [h] at hm
        simp [cutting,run,h,hm]
        exact ir d (by simpa [trace,raws,hm] using enough)
    | inl j =>
      have hr : raws (trace (.ask (.inl j) l r) bits) =
          raws (if bits (.inl j) then trace r bits else trace l bits) + 1 := by simp [trace,raws]
      cases d with
      | zero => rw [hr] at enough; omega
      | succ k =>
        rw [hr] at enough
        cases h:bits (.inl j) <;> simp [cutting,run,h] at enough ⊢
        · exact il k (by omega)
        · exact ir k (by omega)

theorem high_read_budget {R A:Type} (t:Tree (Sum R A)) (bits:Sum R A→Bool)
    (bd:depth t ≤ 3) (h:0 < extras (trace t bits)) : raws (trace t bits) ≤ 2 := by
  have hlen:=trace_length t bits; have hp:=partition (trace t bits)
  omega

def reSign {I:Type} (s:Bool) : Tree I → Tree I
| .leaf b => .leaf (s ^^ b)
| .ask i l r => .ask i (reSign s l) (reSign s r)

theorem reSign_depth {I:Type} (s:Bool) (t:Tree I) :
    depth (reSign s t) = depth t := by
  induction t with
  | leaf b => rfl
  | ask i l r il ir => simp [reSign,depth,il,ir]

theorem reSign_value {I:Type} (s:Bool) (t:Tree I) (x:I→Bool) :
    run (reSign s t) x = (s ^^ run t x) := by
  induction t with
  | leaf b => rfl
  | ask i l r il ir => cases h:x i <;> simp [reSign,run,h,il,ir]

/-- Short two-pair data on one same-label flat force a constraint on every
actual source row with that label, not just on synthetic legal extensions. -/
theorem shared_label_constraint {n m:Nat} {R A:Type} (label:A→Bool)
    (g:R→X m) (b:R→Bool) (bits:X m→Sum R A→Bool)
    (raw:∀ x r, bits x (.inl r)=bank g b x r)
    (C:X n→X m) (P:X m→X n) (e:X m→Bool) (q r:X m) (s:Bool)
    (form:∀ p x, parity p (C x) = (e p ^^ parity (P p) x))
    (qs:∀ x, parity q (C x) = (s ^^ parity (P q) x))
    (hit:P r=P q)
    (only:∀ js, js.length ≤ 2 → P (subsum g js)=P q → subsum g js=r)
    (flat:∀ x a, bits (C x) (.inr a)=label a)
    (t:Tree (Sum R A)) (cap:depth t ≤ 3) (right:∀ x,run t (bits x)=parity q x)
    (uses:∀ x, 0 < extras (trace t (bits x))) :
    ∀ x, (∀ a, bits x (.inr a)=label a) →
      parity (plus q r) x = (s ^^ e r) := by
  let T := cutting label t 2
  have td : depth (reSign s T) ≤ 2 := by rw [reSign_depth]; exact cutting_depth label t 2
  have eval : ∀ x, (∀ a, bits x (.inr a)=label a) →
        outputs g b (reSign s T) x = (s ^^ parity q x) := by
    intro x hx
    unfold outputs
    rw [reSign_value]
    have he : (fun r => bits x (.inl r)) = bank g b x := funext (raw x)
    have hr := cutting_correct label t 2 (bits x) hx (high_read_budget t _ cap (uses x))
    rw [he,right x] at hr
    rw [hr]
  have ok : ∀ x, outputs g b (reSign s T) (C x)=parity (P q) x := by
    intro x; rw [eval _ (flat x),qs x]
    cases s <;> cases parity (P q) x <;> rfl
  have H := forced_global_character g b 2 C P e (P q) r form only hit (reSign s T) td ok
  intro x hx
  have hh := (eval x hx).symm.trans (H x)
  rw [parity_add]
  cases h₁:s <;> cases h₂:e r <;> cases h₃:parity q x <;> cases h₄:parity r x <;> simp [h₁,h₂,h₃,h₄] at hh ⊢

theorem capacity {xs:List Nat} (small:∀ x∈xs, x≤2) :
    xs.sum ≤ 2*xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have hx:=small x (by simp)
    have h:=ih (fun y hy=>small y (by simp [hy]))
    simp at *; omega

theorem everything_paired (xs:List Nat) (small:∀ x∈xs, x≤2)
    (sat:xs.sum=2*xs.length) : ∀ x∈xs, x=2 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx:=small x (by simp)
    have h : ∀ y∈xs, y≤2 := fun y hy=>small y (by simp [hy])
    have le := capacity h
    have tx : x=2 := by simp at sat; omega
    have ts : xs.sum=2*xs.length := by simp at sat; omega
    intro y hy
    rcases List.mem_cons.mp hy with he|ht
    · exact he.trans tx
    · exact ih h ts y ht

theorem sixteen_in_eight (sizes:List Nat) (labels:sizes.length=8)
    (total:sizes.sum=16) (cap:∀ x∈sizes, x≤2) : ∀ x∈sizes, x=2 :=
  everything_paired sizes cap (by omega)

#print axioms sixteen_in_eight
#print axioms cutting_depth
#print axioms cutting_correct
#print axioms high_read_budget
#print axioms shared_label_constraint
end Collision
