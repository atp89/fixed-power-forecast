module

public import Jet
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Finite-sample lower and uniform upper bounds for approximate expansions -/

@[expose] public section
noncomputable section
namespace PhaseGrid

open Finset
variable {ι T J : Type} [Fintype ι] [DecidableEq ι]

/-- A linear family of paths. T can include both time and a channel index. -/
def path (B : ι → T → ℝ) (a x : ι → ℝ) (t : T) : ℝ :=
  ∑ i, B i t * (a i * x i)

private theorem extract [Fintype J] (B : ι → T → ℝ)
    (a x : ι → ℝ) (node : J → T) (L : ι → J → ℝ)
    (dual : ∀ i k, (∑ j, L i j * B k (node j)) = if i = k then 1 else 0)
    (i : ι) : (∑ j, L i j * path B a x (node j)) = a i * x i := by
  simp only [path,Finset.mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← Finset.sum_mul,dual]
  simp

/-- If every coefficient vector in a box is realized up to residual R,
and the basis has a left inverse at finitely many nodes, any uniform
path code of accuracy C needs at least the indicated product of sizes.
The decoder is an arbitrary function on the whole observation domain. -/
theorem pathLower [Fintype J] (B : ι → T → ℝ)
    (a : ι → ℝ) (an : ∀ i, a i ≠ 0) (node : J → T) (L : ι → J → ℝ)
    (dual : ∀ i k, (∑ j, L i j * B k (node j)) = if i = k then 1 else 0)
    (m : ι → ℕ) (C R : ℝ)
    (scale : ∀ i, (m i : ℝ) * ((∑ j, |L i j|) * (R+C)) ≤ |a i| / 2)
    (F : (ι → ℝ) → T → ℝ)
    (model : ∀ x, (∀ i, 0 ≤ x i ∧ x i ≤ 1) → ∀ t, |F x t - path B a x t| ≤ R)
    (M : Type) [Fintype M] (enc : (ι → ℝ) → M) (dec : M → T → ℝ)
    (err : ∀ x, (∀ i, 0 ≤ x i ∧ x i ≤ 1) → ∀ t, |F x t - dec (enc x) t| ≤ C) :
    ∏ i, m i ≤ Fintype.card M := by
  apply cubeLower m M enc (fun z i => (∑ j, L i j * dec z (node j)) / a i)
  intro x hx i
  have hn := an i
  have hp := abs_pos.mpr hn
  let y := dec (enc x)
  have he (t : T) : |path B a x t - y t| ≤ R + C := by
    have hh := abs_sub_le (path B a x t) (F x t) (y t)
    rw [abs_sub_comm (path B a x t) (F x t)] at hh
    exact hh.trans (add_le_add (model x hx t) (err x hx t))
  have hs : |a i * x i - ∑ j, L i j * y (node j)| ≤ (∑ j, |L i j|) * (R+C) := by
    rw [← extract B a x node L dual i, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (he _) (abs_nonneg _)
  have step := (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) (m i))).trans (scale i)
  change |(m i : ℝ) * (x i - (∑ j, L i j * y (node j)) / a i)| ≤ 1 / 2
  rw [← mul_le_mul_iff_right₀ hp, ← abs_mul, mul_left_comm, mul_sub,
      mul_div_cancel₀ _ hn, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  linarith

omit [DecidableEq ι] in
/-- Uniform upper bound on the same path problem from product quantization.
The state type and the map to coefficients are unrestricted. -/
theorem pathUpper {X : Type} (B : ι → T → ℝ) (a : ι → ℝ)
    (m : ι → ℕ) (hm : ∀ i, 0 < m i) (C R : ℝ)
    (scale : ∀ t, R + (∑ i, |B i t * a i| * ((1/2:ℝ) / (m i : ℝ))) ≤ C)
    (F : X → T → ℝ) (x : X → ι → ℝ)
    (box : ∀ u i, 0 ≤ x u i ∧ x u i ≤ 1)
    (model : ∀ u t, |F u t - path B a (x u) t| ≤ R) :
    ∃ enc : X → (∀ i, Fin (m i)), ∃ dec : (∀ i, Fin (m i)) → T → ℝ,
      ∀ u t, |F u t - dec (enc u) t| ≤ C := by
  obtain ⟨e,d,h⟩ := cubeUpper m hm
  refine ⟨fun u => e (x u),fun z => path B a (d z),?_⟩
  intro u t
  let y := d (e (x u))
  refine (abs_sub_le (F u t) (path B a (x u) t) (path B a y t)).trans ?_
  refine le_trans (add_le_add (model u t) ?_) (scale t)
  unfold path
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, ← mul_sub, ← mul_assoc, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hp : (0:ℝ) < m i := Nat.cast_pos.mpr (hm i)
  have hv := h (x u) (box u) i
  rw [abs_mul,abs_of_pos hp] at hv
  rw [le_div_iff₀ hp, mul_comm]
  exact hv

end PhaseGrid
