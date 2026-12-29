module

public import Phase
public import Mathlib.LinearAlgebra.Vandermonde

/-! # Nonvanishing of the two limiting blocks in Section 5.1 -/

@[expose] public section
noncomputable section
namespace PhaseGrid

open Matrix Finset

variable {s : ℕ}

/-- Scaled absolute value of the palinstrophy row factor.
For j positive, its signed value is (-1)^(j-1) times phaseA j / 5. -/
def phaseA : ℕ → ℝ
  | 0 => 0
  | d+1 => 16 * phaseA d + 2^d * (1 + 80*10^d - 45*5^d)

/-- Row and column factors times a transposed Vandermonde matrix. -/
def scaledBlock (r c x : Fin s → ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j => r i * (c j * (x j)^i.val)

private theorem blockDet (r c x : Fin s → ℝ)
    (hr : ∀ i, r i ≠ 0) (hc : ∀ j, c j ≠ 0) (hx : Function.Injective x) :
    (scaledBlock r c x).det ≠ 0 := by
  let V := (Matrix.vandermonde x).transpose
  let W := Matrix.of fun i j => c j * V i j
  have E : scaledBlock r c x = Matrix.of fun i j => r i * W i j := rfl
  rw [E, Matrix.det_mul_column]
  apply mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hr i)
  unfold W
  rw [Matrix.det_mul_row]
  apply mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => hc j)
  unfold V
  rw [Matrix.det_transpose]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr hx

/-- The nodes x,y are the squared scale factors. The order-j coefficient
for the second block is (-1)^(j-1) * phaseA j / 5. -/
def limitBlocks (n ν : ℝ) (x y : Fin s → ℝ) :
    Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ :=
  Matrix.fromBlocks
    (scaledBlock (fun i => (n/2)*(-4*ν)^i.val) (fun j => (x j)⁻¹) x)
    0 0
    (scaledBlock (fun i => (-ν)^i.val * phaseA (i.val+1) / 5) y y)

private theorem matchCoeff (j : ℕ) : phaseA j = Phase.coeff j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [phaseA,Phase.coeff,ih]

/-- The limiting matrix is nonsingular for every positive viscosity and
positive, separately distinct squared scales in the two groups. -/
theorem limitDet (n ν : ℝ) (hn : 0 < n) (hv : 0 < ν)
    (x y : Fin s → ℝ) (xh : ∀ i, 0 < x i) (yh : ∀ i, 0 < y i)
    (xi : Function.Injective x) (yi : Function.Injective y) :
    (limitBlocks n ν x y).det ≠ 0 := by
  unfold limitBlocks
  rw [Matrix.det_fromBlocks_zero₂₁]
  apply mul_ne_zero
  · apply blockDet _ _ _ _ (fun j => inv_ne_zero (xh j).ne') xi
    intro i
    exact mul_ne_zero (div_ne_zero hn.ne' (by norm_num))
      (pow_ne_zero _ (mul_ne_zero (by norm_num) hv.ne'))
  · apply blockDet _ _ _ _ (fun j => (yh j).ne') yi
    intro i
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hv.ne'))
      (by rw [matchCoeff]; exact (Phase.coeff_pos i.val).ne')) (by norm_num)

#print axioms limitDet
end PhaseGrid
