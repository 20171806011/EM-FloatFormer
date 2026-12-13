import Risk
namespace TapeGap
open Dimension
noncomputable section
variable {m L n r k : ℕ}

structure Gap (h : Layout m L) (f : Colors m L) (n k : ℕ)
    (p : ℝ) (lo : 0≤p) (hi : p≤1) : Prop where
  names : Fintype.card (Name m L)=m*L+2
  many_cuts : ∀ i, i≤k+2 → saturated h f (m+L+i) (n-i)
  exact_mass : mass (law p lo hi) (m+L+n) (global h f)=(1-(1-p)^L)*(1-p)^n
  lower : ∀ {V : Type} [Fintype V] (d : Rule V) (s : V) (o : V → Bool),
    exactAt h f (m+L+n) d s o → m*L+2+k+1≤Fintype.card V
  upper : Fintype.card (Extra m L)=m*m+(m*L+2) ∧
    exactAt h f (m+L+n) (lifted h) (copy (start h)) (output f)

/-- Independent of the particular binary window construction. -/
theorem combine_gap {f : Colors m L} (h : Layout m L) (w : Windows f r)
    (enough : k+2+r≤n) (many : (2*k+1)*(k+1)<m)
    (p : ℝ) (lo : 0≤p) (hi : p≤1) : Gap h f n k p lo hi := by
  refine ⟨count_names _ _,?_,probability h f n p lo hi,?_,count_extra _ _,autonomous_upper h f (by omega)⟩
  · intro i le
    exact plateau h w (by omega) (by omega)
  · intro V _ d s o ok
    exact autonomous_cost w enough many ok

/-- A closed arithmetic parametrization. K controls reliability;
    k controls the additive gap. All lane labels are in the state count. -/
def lanes (k : ℕ) := (2*k+1)*(k+1)+1
def blocks (K : ℕ) := 2*K+1
def span (k K : ℕ) := lanes k+lanes k*blocks K+3

theorem sizing (k K : ℕ) :
    let m := lanes k
    let N := blocks K
    let M := span k K
    let n := 2*M+k+2
    Layout m (N*M) ∧ (2*k+1)*(k+1)<m ∧ 0<n ∧ n*K≤N*M := by
  let m := lanes k
  let N := blocks K
  let M := span k K
  have a : k+2≤m := by unfold m lanes;nlinarith
  have b : 1≤N := by unfold N blocks;omega
  have c : M=m+m*N+3 := rfl
  have d : M≤N*M := Nat.le_mul_of_pos_left _ b
  have e : (k+2)*K≤m*N := Nat.mul_le_mul a (by unfold N blocks;omega)
  have large : (2*M+k+2)*K≤N*M := by
    calc
      _ = 2*K*M+(k+2)*K := by ring
      _ ≤ 2*K*M+M := Nat.add_le_add_left (by omega) _
      _ = _ := by unfold N blocks;ring
  exact ⟨⟨by change 2≤m;omega,by change m<N*M;omega⟩,
    Nat.lt_succ_self _,by omega,large⟩

def separation (k K : ℕ) (b : ℝ) :=
  let m := lanes k
  let N := blocks K
  let M := span k K
  let n := 2*M+k+2
  ∃ (h : Layout m (N*M)) (p : ℝ) (lo : 0≤p) (hi : p≤1),
    Gap h (color m N M) n k p lo hi ∧
      b < mass (law p lo hi) (m+N*M+n) (global h (color m N M))

theorem assemble (k K : ℕ) {b : ℝ}
    (risk : ∀ n L : ℕ, 0<n → n*K≤L →
      ∃ p : ℝ, 0≤p ∧ p≤1 ∧ b < (1-(1-p)^L)*(1-p)^n) :
    separation k K b := by
  let m := lanes k
  let N := blocks K
  let M := span k K
  let n := 2*M+k+2
  obtain ⟨h,many,len,large⟩ := sizing k K
  obtain ⟨p,lo,hi,q⟩ := risk n (N*M) len large
  have w : Windows (color m N M) (2*M) := scenery h.count le_rfl
  have cert := combine_gap (n:=n) (k:=k) h w (by unfold n;omega) many p lo hi
  exact ⟨h,p,lo,hi,cert,by rw [cert.exact_mass];exact q⟩

/-- For any prescribed additive advantage k+1 and failure tolerance
    1/u there is a binary, all-words, stationary iid example. -/
theorem amplification (k u : ℕ) (pos : 0<u) :
    separation k (4*u^2) (1-1/(u:ℝ)) :=
  assemble _ _ (fun _ _ len q => small_risk pos len q)

theorem at_99 (k : ℕ) : separation k 760 (99/100) :=
  assemble _ _ (fun _ _ len q => risk_760 len q)

theorem more_than_one : separation 1 760 (99/100) := at_99 1

#print axioms combine_gap
#print axioms sizing
#print axioms assemble
#print axioms amplification
#print axioms at_99
#print axioms more_than_one
end
end TapeGap
