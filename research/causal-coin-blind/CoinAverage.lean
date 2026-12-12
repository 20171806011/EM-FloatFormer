import CoinOdds

noncomputable section
namespace Needle

variable {p q : Bool} {n : ℕ} {F G : Word → ℝ} {d : ℝ}

def avg (p : Bool) : ℕ → (Word → ℝ) → ℝ
  | 0, F => F []
  | n+1, F => pbit p false * avg p n (fun z => F (false::z)) +
              pbit p true * avg p n (fun z => F (true::z))

theorem avg_step (p : Bool) (n : ℕ) (F : Word → ℝ) :
    avg p (n+1) F = pbit p false * avg p n (fun z => F (false::z)) +
      pbit p true * avg p n (fun z => F (true::z)) := rfl

theorem avg_const (p : Bool) (n : ℕ) (c : ℝ) : avg p n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [avg,ih]; cases p <;> norm_num [pbit] <;> ring

theorem avg_add (p : Bool) (n : ℕ) (F G : Word → ℝ) :
    avg p n (fun x => F x + G x) = avg p n F + avg p n G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih => rw [avg,ih,ih,avg_step p n,avg_step p n];ring

theorem avg_scale (p : Bool) (n : ℕ) (a : ℝ) (F : Word → ℝ) :
    avg p n (fun x => a * F x) = a * avg p n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih => rw [avg,ih,ih,avg_step p n];ring

theorem avg_congr (p : Bool) (h : ∀ x : Word, x.length = n → F x = G x) :
    avg p n F = avg p n G := by
  induction n generalizing F G with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [avg,avg,ih (F := fun z => F (false::z)) (G := fun z => G (false::z))
      (fun z l => h _ (by simp [l])),
      ih (F := fun z => F (true::z)) (G := fun z => G (true::z)) (fun z l => h _ (by simp [l]))]

theorem avg_mono (p : Bool) (h : ∀ x : Word, x.length = n → F x ≤ G x) :
    avg p n F ≤ avg p n G := by
  induction n generalizing F G with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [avg,avg]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih (fun z l => h _ (by simp [l]))) (coin_pos _ _).le)
      (mul_le_mul_of_nonneg_left (ih (fun z l => h _ (by simp [l]))) (coin_pos _ _).le)

theorem avg_sub (p : Bool) (n : ℕ) (F G : Word → ℝ) :
    avg p n (fun x => F x - G x) = avg p n F - avg p n G := by
  have t := avg_add p n F (fun x => (-1)*G x)
  rw [avg_scale] at t
  simpa only [sub_eq_add_neg,neg_one_mul] using t

theorem avg_gap (p q : Bool)
    (h : ∀ x y : Word, x.length = n → y.length = n → F x - G y ≤ d) :
    avg p n F - avg q n G ≤ d := by
  have u : ∀ x : Word, x.length = n → F x ≤ d + avg q n G := by
    intro x l
    have b := avg_mono (F := fun _ => F x - d) (G := G) (n := n) q
      (fun y t => by linarith only [h x y l t])
    rw [avg_const] at b
    linarith
  have a := avg_mono (F := F) (G := fun _ => d + avg q n G) p u
  rwa [avg_const,← sub_le_iff_le_add] at a

theorem avg_cat (p : Bool) (m n : ℕ) (F : Word → ℝ) :
    avg p (m+n) F = avg p m (fun x => avg p n (fun y => F (x ++ y))) := by
  induction m generalizing F with
  | zero => simp [avg]
  | succ m ih =>
    rw [Nat.succ_add,avg,ih,ih,avg_step p m]
    simp only [List.cons_append]

theorem avg_swap (p q : Bool) (m n : ℕ) (F : Word → Word → ℝ) :
    avg p m (fun x => avg q n (F x)) = avg q n (fun y => avg p m (fun x => F x y)) := by
  induction m generalizing F with
  | zero => rfl
  | succ m ih =>
    simp only [avg_step p m,avg_add q n,avg_scale q n,ih]

theorem avg_nodes (p : Bool) (n : ℕ) (F : Word → ℝ) (x : Word) :
    nodes n (fun y => iid p y * F y) x = iid p x * avg p n (fun z => F (x ++ z)) := by
  induction n generalizing x with
  | zero => simp [nodes,avg]
  | succ n ih =>
    rw [nodes,ih,ih,avg]
    simp only [List.append_assoc,List.singleton_append,iid_cat,iid]
    ring

end Needle

#print axioms Needle.avg_step
#print axioms Needle.avg_const
#print axioms Needle.avg_add
#print axioms Needle.avg_scale
#print axioms Needle.avg_congr
#print axioms Needle.avg_mono
#print axioms Needle.avg_sub
#print axioms Needle.avg_gap
#print axioms Needle.avg_cat
#print axioms Needle.avg_swap
#print axioms Needle.avg_nodes
