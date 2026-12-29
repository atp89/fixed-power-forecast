module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Algebra.Monoid

/-! # Polynomial sampling under locally sparse linear constraints -/

@[expose] public section
noncomputable section
namespace PhaseGrid

open Finset Polynomial
open scoped BigOperators

variable {ι β : Type} [Fintype ι] [DecidableEq ι]

/-- Column j is a polynomial curve, sampled at the parameter x j. -/
def sample (P : ι → ι → ℝ[X]) (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (P i j).eval (x j)

/-- An affine constraint is violated at x when this value is zero. -/
def form (a x : ι → ℝ) (b : ℝ) : ℝ := b + ∑ j, a j * x j

/-- A nonsingular sample of polynomial columns can be moved to prescribed
finite real grids avoiding arbitrary affine hyperplanes. At each coordinate the
grid must exceed the degree plus the number of constraints involving it.
The constraints need not hold at the starting sample. -/
theorem sparseGrid (P : ι → ι → ℝ[X]) (d : ℕ)
    (hd : ∀ i j, (P i j).natDegree ≤ d)
    (hP : ∃ x, (sample P x).det ≠ 0)
    (a : β → ι → ℝ) (b : β → ℝ)
    (active : ι → Finset β) (S : ι → Finset ℝ)
    (cover : ∀ r i, a r i ≠ 0 → r ∈ active i)
    (size : ∀ i, d + (active i).card < (S i).card) :
    ∃ x, (sample P x).det ≠ 0 ∧ (∀ i, x i ∈ S i) ∧
      ∀ r, form (a r) x (b r) = 0 → ∀ i, a r i = 0 := by
  sorry

variable {s : ℕ} {α : Type} [Fintype α]

/-- Number of steps in the integer grid, whose endpoints are included. -/
def budget (s : ℕ) := 156*s^2 + 20*s + 2

/-- Sufficient square cutoff for the selected scales and s forcing shifts. -/
def cutoff (s K n : ℕ) := 3 * (K + budget s + 1) + (s+1)*n

/-- Select bounded integer scales simultaneously. For every set of 4s
linear frequency labels, each coordinate participating in at most three,
there are no accidental coincidences or additive triples. All identities
that hold at the chosen tuple hold as formal linear relations. The
polynomial matrix retains nonzero determinant. -/
theorem triadGrid (s K n : ℕ) (hs : 1 ≤ s)
    (P : ι → ι → ℝ[X])
    (hd : ∀ i j, (P i j).natDegree ≤ 6*s*(2*s+1)+2*s+2)
    (hP : ∃ x, (sample P x).det ≠ 0)
    (w : α → ι → ℝ) (hc : Fintype.card α = 4*s)
    (hw : ∀ i, (univ.filter fun a => w a i ≠ 0).card ≤ 3) :
    ∃ m : ι → ℕ, (∀ i, K < m i ∧ m i ≤ K + budget s + 1 ∧
        3*m i + (s+1)*n ≤ cutoff s K n) ∧
      (sample P (fun i => (m i : ℝ))).det ≠ 0 ∧
      (∀ a b, form (w a - w b) (fun i => (m i : ℝ)) 0 = 0 → w a = w b) ∧
      ∀ a b c, form (w a + w b - w c) (fun i => (m i : ℝ)) 0 = 0 → w a + w b = w c := by
  sorry

/-- Select frequencies and a common open amplitude interval for a finite
family of polynomial matrices. B records columns with their prescribed
amplitude powers divided out. At nonresonant integer samples, scaling
their constant terms by H must give the same polynomial columns P in
every model. The raw matrices recover the powers d of the amplitude. -/
theorem commonCutoff {γ : Type} [Fintype γ] (s K n : ℕ) (hs : 1 ≤ s)
    (P : ι → ι → ℝ[X]) (hd : ∀ i j, (P i j).natDegree ≤ 6*s*(2*s+1)+2*s+2)
    (hP : ∃ x, (sample P x).det ≠ 0)
    (w : α → ι → ℝ) (hc : Fintype.card α = 4*s)
    (hw : ∀ i, (univ.filter fun a => w a i ≠ 0).card ≤ 3)
    (H : (ι → ℕ) → ι → ℝ) (d : ι → ℕ) (B : (ι → ℕ) → γ → Matrix ι ι ℝ[X])
    (agree : ∀ m : ι → ℕ, (∀ i, K < m i ∧ 3*m i + (s+1)*n ≤ cutoff s K n) →
      (∀ a b, form (w a - w b) (fun i => (m i : ℝ)) 0 = 0 → w a = w b) →
      (∀ a b c, form (w a + w b - w c) (fun i => (m i : ℝ)) 0 = 0 → w a + w b = w c) →
      ∀ a i j, (P i j).eval (m j : ℝ) = H m j * (B m a i j).eval 0) :
    ∃ m : ι → ℕ, (∀ i, K < m i ∧ m i ≤ K + budget s + 1 ∧
        3*m i + (s+1)*n ≤ cutoff s K n) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → ∀ a,
        (Matrix.of fun i j => ε ^ d j * (B m a i j).eval ε).det ≠ 0 := by
  sorry

open Matrix Filter
open scoped Topology

/-- Scaled absolute value of the palinstrophy row factor.
For j positive, its signed value is (-1)^(j-1) times phaseA j / 5. -/
def phaseA : ℕ → ℝ
  | 0 => 0
  | d+1 => 16 * phaseA d + 2^d * (1 + 80*10^d - 45*5^d)

/-- Row and column factors times a transposed Vandermonde matrix. -/
def scaledBlock (r c x : Fin s → ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j => r i * (c j * (x j)^i.val)

/-- The nodes x,y are the squared scale factors. The order-j coefficient
for the second block is (-1)^(j-1) * phaseA j / 5. -/
def limitBlocks (n ν : ℝ) (x y : Fin s → ℝ) :
    Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ :=
  Matrix.fromBlocks
    (scaledBlock (fun i => (n/2)*(-4*ν)^i.val) (fun j => (x j)⁻¹) x)
    0 0
    (scaledBlock (fun i => (-ν)^i.val * phaseA (i.val+1) / 5) y y)

/-- Supply entrywise limiting estimates and the cleared constant term
identities. The grid choice, the limiting determinant and an interval
valid for every member of the finite model family then follow. -/
theorem cutoffFromRay {γ : Type} [Fintype γ] (K n : ℕ) (hs : 1 ≤ s)
    (hn : 0 < (n : ℝ)) (ν : ℝ) (hv : 0 < ν)
    (x y : Fin s → ℝ) (xh : ∀ i, 0 < x i) (yh : ∀ i, 0 < y i)
    (xi : Function.Injective x) (yi : Function.Injective y)
    (P : (Fin s ⊕ Fin s) → (Fin s ⊕ Fin s) → ℝ[X])
    (hd : ∀ i j, (P i j).natDegree ≤ 6*s*(2*s+1)+2*s+2)
    (t r c : ℕ → (Fin s ⊕ Fin s) → ℝ)
    (h : ∀ i j, Tendsto (fun l => r l i * (c l j * (P i j).eval (t l j)))
          atTop (𝓝 (limitBlocks n ν x y i j)))
    (w : α → (Fin s ⊕ Fin s) → ℝ) (hc : Fintype.card α = 4*s)
    (hw : ∀ i, (univ.filter fun a => w a i ≠ 0).card ≤ 3)
    (H : ((Fin s ⊕ Fin s) → ℕ) → (Fin s ⊕ Fin s) → ℝ)
    (d : (Fin s ⊕ Fin s) → ℕ)
    (B : ((Fin s ⊕ Fin s) → ℕ) → γ → Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ[X])
    (agree : ∀ m : (Fin s ⊕ Fin s) → ℕ, (∀ i, K < m i ∧ 3*m i + (s+1)*n ≤ cutoff s K n) →
      (∀ a b, form (w a - w b) (fun i => (m i : ℝ)) 0 = 0 → w a = w b) →
      (∀ a b c, form (w a + w b - w c) (fun i => (m i : ℝ)) 0 = 0 → w a + w b = w c) →
      ∀ a i j, (P i j).eval (m j : ℝ) = H m j * (B m a i j).eval 0) :
    ∃ m : (Fin s ⊕ Fin s) → ℕ, (∀ i, K < m i ∧ m i ≤ K + budget s + 1 ∧
        3*m i + (s+1)*n ≤ cutoff s K n) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → ∀ a,
        (Matrix.of fun i j => ε ^ d j * (B m a i j).eval ε).det ≠ 0 := by
  sorry

end PhaseGrid
