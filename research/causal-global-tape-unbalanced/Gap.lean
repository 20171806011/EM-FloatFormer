import Threshold
import Mathlib.Data.Fintype.Option

namespace Separation
noncomputable section
open Dimension
set_option maxRecDepth 4096

variable {U V : Type} {L n k j : ℕ}

def staged (s : V) : List (Rule V) → Word → V
  | d::ds,a::xs => staged (d s a) ds xs
  | _,_ => s

theorem staged_join (s : V) (a b : List (Rule V)) (x y : Word) (l : x.length=a.length) :
    staged s (a++b) (x++y)=staged (staged s a x) b y := by
  induction a generalizing s x with
  | nil => simp at l;subst x;rfl
  | cons d a ih =>
    cases x with
    | nil => simp at l
    | cons v x => exact ih (d s v) x (Nat.succ.inj l)

theorem clocked_cost [Fintype U] [Fintype V] {P : Script U}
    (sat : saturated P j k) (a b : List (Rule V)) (len : a.length=j) (s : V) (o : V → Bool)
    (ok : ∀ x : Word, x.length=j+k → o (staged s (a++b) x)=target P x) :
    Fintype.card U≤Fintype.card V := by
  obtain ⟨w,l,h⟩ := sat
  apply Fintype.card_le_of_injective (fun u => staged s a (w u))
  intro u v eq
  by_contra ne
  obtain ⟨y,ly,diff⟩ := h u v ne
  have p := ok (w u++y) (by simp [l,ly])
  have q := ok (w v++y) (by simp [l,ly])
  rw [staged_join _ _ _ _ _ ((l u).trans len.symm)] at p
  rw [staged_join _ _ _ _ _ ((l v).trans len.symm)] at q
  exact diff (p.symm.trans ((congrArg (fun z => o (staged z b y)) eq).trans q))

/-- One concrete script and iid law. All rival initial names, output maps,
    and transition tables are quantified; the upper bound names the implementation. -/
structure Gap (h : 4≤L) (f : Fin L → Bool) (n : ℕ) (p : ℝ) (lo : 0≤p) (hi : p≤1) : Prop where
  size : Fintype.card (Name L)=L+2
  three : saturated (script h f) L n ∧ saturated (script h f) (L+1) (n-1) ∧
    saturated (script h f) (L+2) (n-2)
  exactRisk : mass (law p lo hi) (L+n) (global h f) = (1-(1-p)^(L-1))*(1-p)^n
  lower : ∀ {V : Type} [Fintype V] (d : Rule V) (s : V) (o : V → Bool),
    exactAt (script h f) (L+n) d s o → L+3≤Fintype.card V
  upper : Fintype.card (Option (Name L))=L+3 ∧ exactAt (script h f) (L+n)
    (extra (script h f)) none (extraOut (script h f))

theorem construction {N M : ℕ} (eq : M=N+5) (h : 4≤N*M) (len : 2*M+2≤n)
    (even : ∃ m, N*M=2*m) (p : ℝ) (lo : 0≤p) (hi : p≤1) :
    Gap h (color N M) n p lo hi := by
  refine ⟨count_names _,all_cuts (marked eq h) (scenery eq) len,
    probability h _ n p lo hi,?_,?_,upper _ _⟩
  · intro V _ d s o sol
    exact deterministic_cost (marked eq h) (scenery eq) len even sol
  · rw [Fintype.card_option,count_names]

/-- For any K,t the long block has length exactly K times the short block. -/
theorem explicit_family (K t : ℕ) (k : 0<K) (z : 2≤t) (p : ℝ) (lo : 0≤p) (hi : p≤1) :
    let N := 2*t*K
    let M := N+5
    let n := 2*t*M
    10≤n ∧ N*M=K*n ∧ ∃ h : 4≤N*M, Gap h (color N M) n p lo hi := by
  let N := 2*t*K
  let M := N+5
  let n := 2*t*M
  have n4 : 4≤N := le_trans (by omega : 4≤2*t) (Nat.le_mul_of_pos_right _ k)
  have m9 : 9≤M := by unfold M;omega
  have u : 4*M≤n := Nat.mul_le_mul_right _ (by omega : 4≤2*t)
  have h : 4≤N*M := le_trans n4 (Nat.le_mul_of_pos_right _ (by omega))
  have eq : N*M=K*n := by unfold n N; ring
  refine ⟨by change 10≤n; omega,eq,h,?_⟩
  exact construction (N:=N) (M:=M) rfl h (by change 2*M+2≤n;omega)
    ⟨t*K*M,by unfold N;ring⟩ p lo hi

theorem build {K t : ℕ} (k : 0<K) (z : 2≤t) {b : ℝ}
    (risk : ∀ n : ℕ, 10≤n → ∃ p : ℝ, 0≤p ∧ p≤1 ∧ b < (1-(1-p)^(K*n-1))*(1-p)^n) :
    let N := 2*t*K
    let M := N+5
    let n := 2*t*M
    N*M=K*n ∧ ∃ (h : 4≤N*M) (p : ℝ) (lo : 0≤p) (hi : p≤1),
      Gap h (color N M) n p lo hi ∧ b < mass (law p lo hi) (N*M+n) (global h (color N M)) := by
  let N := 2*t*K
  let M := N+5
  let n := 2*t*M
  have l : 10≤n := (explicit_family K t k z 0 le_rfl (by norm_num)).1
  obtain ⟨p,lo,hi,g⟩ := risk n l
  obtain ⟨_,eq,h,cert⟩ := explicit_family K t k z p lo hi
  refine ⟨eq,h,p,lo,hi,cert,?_⟩
  rw [cert.exactRisk]
  change b < (1-(1-p)^(N*M-1))*(1-p)^n
  rw [show N*M=K*n from eq]
  exact g

theorem example_760 :
    let N := 3040
    let M := 3045
    let n := 12180
    N*M=760*n ∧ ∃ (h : 4≤N*M) (p : ℝ) (lo : 0≤p) (hi : p≤1),
      Gap h (color N M) n p lo hi ∧
        99/100 < mass (law p lo hi) (N*M+n) (global h (color N M)) :=
  build (K:=760) (t:=2) (by decide) le_rfl (fun _ l => risk_760 l)

/-- Arbitrarily close to joint probability one, yet W versus W+1. -/
theorem arbitrary (m : ℕ) (pos : 0<m) :
    let K := 4*m^2+1
    let N := 4*K
    let M := N+5
    let n := 4*M
    N*M=K*n ∧ ∃ (h : 4≤N*M) (p : ℝ) (lo : 0≤p) (hi : p≤1),
      Gap h (color N M) n p lo hi ∧
        1-1/(m:ℝ) < mass (law p lo hi) (N*M+n) (global h (color N M)) :=
  build (K:=4*m^2+1) (t:=2) (by omega) le_rfl (fun _ l => small_risk pos (by omega) le_rfl)

#print axioms staged_join
#print axioms clocked_cost
#print axioms construction
#print axioms explicit_family
#print axioms build
#print axioms example_760
#print axioms arbitrary
end
end Separation
