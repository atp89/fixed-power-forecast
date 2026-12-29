module

public import Blocks
public import Solution
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Algebra.Monoid

/-! # From entrywise limits to a simultaneous cutoff and amplitude -/

@[expose] public section
noncomputable section
namespace PhaseGrid

open Matrix Finset Polynomial Filter
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem detLimit (A : ℕ → Matrix ι ι ℝ) (M : Matrix ι ι ℝ)
    (h : ∀ i j, Tendsto (fun l => A l i j) atTop (𝓝 (M i j))) :
    Tendsto (fun l => (A l).det) atTop (𝓝 M.det) := by
  simp only [Matrix.det_apply']
  refine tendsto_finsetSum _ (fun σ _ => ?_)
  exact tendsto_const_nhds.mul (tendsto_finsetProd _ (fun i _ => h (σ i) i))

/-- The two factors may encode the row rescaling and the reciprocal
column denominators. A nonsingular limit forces a nonsingular sample. -/
theorem raySample (P : ι → ι → ℝ[X])
    (t r c : ℕ → ι → ℝ) (M : Matrix ι ι ℝ) (hm : M.det ≠ 0)
    (h : ∀ i j, Tendsto (fun l => r l i * (c l j * (P i j).eval (t l j)))
          atTop (𝓝 (M i j))) :
    ∃ x, (sample P x).det ≠ 0 := by
  let W := fun l => Matrix.of fun i j => c l j * (sample P (t l)) i j
  let A := fun l => Matrix.of fun i j => r l i * W l i j
  by_contra hb
  apply hm
  refine tendsto_nhds_unique_of_forall (detLimit A M h)
      (tendsto_const_nhds (x := (0 : ℝ))) (fun l => ?_)
  have hz : (sample P (t l)).det = 0 := by
    by_contra hn
    exact hb ⟨t l,hn⟩
  dsimp only [A,W]
  rw [Matrix.det_mul_column, Matrix.det_mul_row, hz, mul_zero, mul_zero]

variable {s : ℕ} {α : Type} [Fintype α]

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
  have hp := raySample P t r c _ (limitDet _ _ hn hv x y xh yh xi yi) h
  exact commonCutoff s K n hs P hd hp w hc hw H d B agree

#print axioms raySample
#print axioms cutoffFromRay
end PhaseGrid
