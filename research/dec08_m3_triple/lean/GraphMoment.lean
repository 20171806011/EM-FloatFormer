import WindowTiles
import Thresholds
import Iteration

namespace M3GraphMoment
open M3WindowTiles

/-- Integer data of a nonempty height graph. Bounds survive deleting edges.
B dominates both the initial count and the product of the rectangle constant
m with the window slope. The window bound is required at every width. -/
structure Band (B m : Nat) where
  rows : List Nat
  cols : List Nat
  g : Graph
  hr : rows.Nodup
  hc : cols.Nodup
  positive : 0 < mass rows cols g
  global : mass rows cols g ≤ B
  rectangle : M3Dec08Wedges.rect rows cols g m
  windows : ∀ (w : Nat) (b : Tile), 0 < w → mass rows cols (child g w b)*m ≤ B*w

def E {B m : Nat} (x : Band B m) := mass x.rows x.cols x.g
def A {B m : Nat} (x : Band B m) := x.rows.length + x.cols.length

private theorem vertices_pos (i j e : Nat) (hp : 0 < e) (h : e ≤ i*j) : 0 < i+j := by
  by_cases hi : i=0
  · simp_all
  · omega

/-- This child contains the actual selected edges and reindexes to their
participating vertices before a later iteration uses the density. -/
theorem actual_child {B m : Nat} (x : Band B m) (hm : 0 < m) (s k : Nat)
    (hk : 0 < k) (budget : 2*loss x.rows x.cols m s k ≤ k*E x) :
    ∃ y : Band B m, k*A y ≤ 36*E y ∧ E y*m ≤ B*(s+1) ∧ (s=0 → E y ≤ 1) := by
  let cap := (B*(s+1))/m
  have win (b) : mass x.rows x.cols (child x.g (s+1) b) ≤ cap :=
    (Nat.le_div_iff_mul_le hm).2 (x.windows (s+1) b (by omega))
  obtain ⟨b,hp,hd,he⟩ := from_graph x.rows x.cols x.g m s k cap x.hr x.hc x.rectangle
    x.positive hk budget win
  let p := child (M3Dec08Wedges.good x.rows x.cols x.g s k) (s+1) b
  have sub := selected_subgraph x.rows x.cols x.g s k b
  have same := trim_mass x.rows x.cols p
  have nd := trim_nodup x.rows x.cols p x.hr x.hc
  let y : Band B m := {
    rows := trimRows x.rows x.cols p, cols := trimCols x.rows x.cols p, g := p
    hr := nd.1, hc := nd.2, positive := by rw [same]; exact hp
    global := by rw [same]; exact Nat.le_trans (mass_sub _ _ _ p sub) x.global
    rectangle := trim_rect _ _ _ p _ sub x.rectangle
    windows := by
      intro w tile hw
      exact Nat.le_trans (Nat.mul_le_mul_right m (trim_window _ _ _ p sub w tile))
        (x.windows w tile hw) }
  have ey : E y = mass x.rows x.cols p := same
  have ay : A y = size x.rows x.cols p := trim_size _ _ p
  refine ⟨y,?_,?_,?_⟩
  · rw [ey,ay]; exact hd
  · rw [ey]; exact (Nat.le_div_iff_mul_le hm).1 he
  · intro hs
    rw [ey]
    subst s
    exact singleton_window _ _ _ b x.hr x.hc

def D {B m : Nat} (x : Band B m) := M3Thresholds.den (E x) (A x)

private theorem nonempty_vertices {B m : Nat} (x : Band B m) : 0 < A x :=
    vertices_pos _ _ _ x.positive (cart_cap _ _ _)

/-- All hypotheses of the abstract iteration now follow from the Boolean
matrix, geometry inherited by its actual child, and explicit integer
choices for the radius and the central neighbor threshold. -/
theorem advance {B m : Nat} (x : Band B m) (hm : 0 < m) :
    D x ^ 3 ≤ 32768*B ∨ ∃ y : Band B m,
    D x ≤ 2304*D y ∧ E y*D x^3 ≤ (32768*B)*E x := by
  have hb := Nat.lt_of_lt_of_le x.positive x.global
  have hc := cart_cap x.rows x.cols x.g
  have cap : E x ≤ (x.rows.length + x.cols.length)^2 := by
    apply Nat.le_trans hc
    have h₁ : x.rows.length ≤ x.rows.length + x.cols.length := by omega
    have h₂ : x.cols.length ≤ x.rows.length + x.cols.length := by omega
    simpa [Nat.pow_succ] using Nat.mul_le_mul h₁ h₂
  rcases M3Thresholds.step_arithmetic _ _ (E x) m B (nonempty_vertices x) hb x.global cap with
      done | ⟨hk, budget, step⟩
  · exact Or.inl done
  · let k := E x / (16 * A x)
    let s := 1024*m*(A x)^3/(E x)^2
    obtain ⟨y,hd,hw,hone⟩ := actual_child x hm s k hk budget
    exact Or.inr ⟨y,step (E y) (A y) (nonempty_vertices y) hd hw hone⟩

/-- For every finite nonempty graph satisfying the two hereditary geometric
counts and E ≤ B, and every positive integral physical product scale m.
There is no external descent, good-set selection or parameter-budget premise. -/
theorem graph_density_moment {B m : Nat} (x : Band B m) (hm : 0 < m) (k : Nat) :
    D x ^ (3*k) ≤ (32768^k*2304^(3*k*k))*B^(k+1) := by
  have hb : E x ≤ 1*B := by simpa [E] using x.global
  have mom := M3Iteration.density_moment D E B 32768 1 2304 (by decide)
    (fun y : Band B m => y.positive) (fun y => advance y hm) x hb k
  simpa using mom

/-- Height bands from different actions may have different positive mixed
product bounds. They share one ambient count/window parameter B. -/
abbrev BandAt (B : Nat) := (m : Nat) × Band B (m+1)

def edgeTotal {B : Nat} (xs : List (BandAt B)) := (xs.map (fun x => E x.2)).sum
def labelTotal {B : Nat} (xs : List (BandAt B)) := (xs.map (fun x => A x.2)).sum

private theorem maximum {α : Type} (xs : List α) (f : α → Nat) (h : xs ≠ []) :
    ∃ x ∈ xs, ∀ y ∈ xs, f y ≤ f x := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases hn : xs = []
    · subst xs; simp
    · obtain ⟨x,hx,bound⟩ := ih hn
      by_cases cmp : f x ≤ f a
      · refine ⟨a,by simp,?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | ht
        · omega
        · exact Nat.le_trans (bound y ht) cmp
      · refine ⟨x,by simp [hx],?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | ht
        · omega
        · exact bound y ht

/-- Directly select the worst density from the finite height list: the
geometric input is its total label budget, and the physical mass bound is
given only for the sum of all its bin-pair counts. -/
theorem physical_band_choice {B : Nat} (xs : List (BandAt B)) (n L N P : Nat)
    (hn : 0<n) (massBound : n^5 ≤ L*N*edgeTotal xs)
    (labels : labelTotal xs ≤ P*n) :
    ∃ x ∈ xs, n^4 ≤ (L*P)*N*D x.2 := by
  have ne : xs ≠ [] := by
    intro no; subst xs
    simp [edgeTotal] at massBound
    omega
  obtain ⟨x,hx,top⟩ := maximum xs (fun b => D b.2) ne
  have go (ys : List (BandAt B)) (sub : ys ⊆ xs) :
      edgeTotal ys ≤ D x.2 * labelTotal ys := by
    induction ys with
    | nil => simp [edgeTotal,labelTotal]
    | cons y ys ih =>
      have h₁ := (M3Thresholds.den_spec (E y.2) (A y.2) (nonempty_vertices y.2)).1
      change E y.2 ≤ D y.2 * A y.2 at h₁
      have h₂ := Nat.mul_le_mul_right (A y.2) (top y (sub (by simp)))
      have ht := ih (fun z hz => sub (by simp [hz]))
      change E y.2 + edgeTotal ys ≤ D x.2 * (A y.2 + labelTotal ys)
      rw [Nat.mul_add]
      exact Nat.add_le_add (Nat.le_trans h₁ h₂) ht
  have hs := go xs (by simp)
  have h₃ := Nat.mul_le_mul_left (D x.2) labels
  have h₄ := Nat.mul_le_mul_left (L*N) (Nat.le_trans hs h₃)
  refine ⟨x,hx, Nat.le_of_mul_le_mul_right (c := n) ?_ hn⟩
  grind

/-- A finite-scale memory certificate for the physical input budgets.
There is no externally supplied graph of maximal density. -/
theorem band_memory_moment (n B0 L N P k : Nat) (xs : List (BandAt (B0*n)))
    (hn : 0<n) (hk : 0<k) (massBound : n^5 ≤ L*N*edgeTotal xs)
    (labels : labelTotal xs ≤ P*n) :
    n^(11*k-1) ≤ (L*P)^(3*k) * (32768^k*2304^(3*k*k)*B0^(k+1)) * N^(3*k) := by
  obtain ⟨x,_,h⟩ := physical_band_choice xs n L N P hn massBound labels
  have mom := graph_density_moment x.2 (by omega) k
  apply M3Iteration.memory_moment n N (D x.2) k (L*P) _ hn hk h
  rw [Nat.mul_pow] at mom
  simpa [Nat.mul_assoc] using mom

#print axioms actual_child
#print axioms advance
#print axioms graph_density_moment
#print axioms physical_band_choice
#print axioms band_memory_moment

end M3GraphMoment
