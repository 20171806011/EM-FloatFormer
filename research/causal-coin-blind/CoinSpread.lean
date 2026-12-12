import CoinSmooth
import CoinExchange

noncomputable section
namespace Needle

variable {S : Type} {D : Device S} {T w m n : ℕ} {b : ℝ}

def afterBlock (D : Device S) (p : Bool) (n : ℕ) (x : Word) :=
  avg p n (fun z => out D (x ++ z))

theorem after_mass (c : ByCount D T) (p : Bool) (x : Word) (t : x.length+n = T) :
    afterBlock D p n x = mass p n (fun k => value D T (heads x+k)) := by
  apply avg_congr
  intro z l
  rw [by_value c _ (by rw [List.length_append,l,t]),heads_append]

theorem perturb (c : ByCount D T) (p : Bool) (x u v : Word)
    (a : x.length+w+n = T) (i : u.length = w) (j : v.length = w)
    (h : b^2 ≤ (3/4)*((n:ℝ)+1)) :
    b * (afterBlock D p n (x ++ u) - afterBlock D p n (x ++ v)) ≤ w := by
  have f := heads_le u
  have g := heads_le v
  rw [after_mass c p _ (by rw [List.length_append,i,a]),
      after_mass c p _ (by rw [List.length_append,j,a]),heads_append,heads_append]
  have r (k : ℕ) : 0 ≤ value D T k ∧ value D T k ≤ 1 :=
    D.valid _ _
  exact smooth_pair (p := p) (n := n) (i := heads x + heads u) (j := heads x + heads v)
    (w := w) (value D T) r b h (by omega) (by omega)

theorem scaled_gap {F G : Word → ℝ} (p q : Bool) {s : ℝ}
    (h : ∀ x y : Word, x.length = n → y.length = n → b*(F x - G y) ≤ s) :
    b*(avg p n F - avg q n G) ≤ s := by
  rw [mul_sub,← avg_scale,← avg_scale]
  exact avg_gap p q (fun x y l k => by rw [← mul_sub]; exact h x y l k)

/-- Equal terminals after an appropriate pair of w-bit bridges, then a
smooth tail, give a uniform bound over *arbitrary* equal-length prefixes. -/
theorem spread [Fintype S] (c : ByCount D T) (d : Fintype.card S ≤ w)
    (p : Bool) {x y : Word} (l : x.length = y.length) (t : x.length+w+n = T)
    (h : b^2 ≤ (3/4)*((n:ℝ)+1)) :
    b*(afterBlock D p (w+n) x - afterBlock D p (w+n) y) ≤ 2*w := by
  obtain ⟨i,j,u,v,e⟩ := bridge c d l t
  have k : afterBlock D p n (x ++ row w i) = afterBlock D p n (y ++ row w j) :=
    avg_congr p e
  rw [afterBlock,afterBlock,avg_cat p w n,avg_cat p w n]
  apply scaled_gap
  intro a z la lz
  simp only [← List.append_assoc]
  have q := perturb c p x a (row w i) t la (row_length u) h
  have r := perturb c p y (row w j) z (by omega) (row_length v) lz h
  unfold afterBlock at k q r
  rw [k] at q
  linarith only [q,r]

def crossed (D : Device S) (p q : Bool) (m n : ℕ) :=
  avg p m (afterBlock D q n)

theorem crossed_symm (c : ByCount D T) (p q : Bool) (l : m+n = T) :
    crossed D p q m n = crossed D q p n m := by
  unfold crossed afterBlock
  rw [avg_swap p q m n (fun x y => out D (x ++ y))]
  apply avg_congr
  intro y j
  apply avg_congr
  intro x i
  exact c _ _ (by rw [List.length_append,i,j,l]) (by rw [List.length_append,i,j];omega)
    (by rw [heads_append,heads_append,Nat.add_comm])

theorem crossed_diag (p : Bool) (l : m+n = T) :
    crossed D p p m n = avg p T (out D) := by
  rw [← l,avg_cat]
  rfl

theorem switch_first [Fintype S] (c : ByCount D T) (d : Fintype.card S ≤ w)
    (p q r : Bool) (l : m+n = T) (v : w ≤ n) (h : b^2 ≤ (3/4)*(((n-w:ℕ):ℝ)+1)) :
    b*(crossed D p r m n - crossed D q r m n) ≤ 2*w := by
  apply scaled_gap
  intro x y a z
  have f := spread (x := x) (y := y) c d r (by omega) (by omega) h
  rwa [Nat.add_sub_of_le v] at f

theorem report_gap [Fintype S] (c : ByCount D T) (d : Fintype.card S ≤ w)
    (v : 2*(w+n) ≤ T) (h : b^2 ≤ (3/4)*((n:ℝ)+1)) :
    b*(avg true T (out D) - avg false T (out D)) ≤ 4*w := by
  let a := w+n
  let j := T-a
  have u : a+j = T := by unfold a j;omega
  have i : j+a = T := by omega
  have t : a ≤ j := by unfold a j;omega
  have k : n ≤ j-w := by unfold a at t;omega
  have q := switch_first c d true false true u (by omega)
    (h.trans (by have y : (n:ℝ) ≤ ((j-w:ℕ):ℝ) := by exact_mod_cast k
                 linarith))
  have r := switch_first c d true false false i (by unfold a;omega)
    (by rwa [show a-w = n by unfold a;omega])
  rw [crossed_diag _ u,crossed_symm c _ _ u] at q
  rw [crossed_diag _ i] at r
  linarith only [q,r]

end Needle

#print axioms Needle.after_mass
#print axioms Needle.perturb
#print axioms Needle.scaled_gap
#print axioms Needle.spread
#print axioms Needle.crossed_symm
#print axioms Needle.crossed_diag
#print axioms Needle.switch_first
#print axioms Needle.report_gap
