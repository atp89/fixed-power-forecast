module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! # Exact minimax coding for a rescaled derivative cube -/
@[expose] public section
noncomputable section
namespace PhaseGrid

open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Every m i is a positive resolution. The worst error in coordinate i is
at most 1/(2 m i). The encoder may depend arbitrarily on the full point. -/
def cubeCode (m : ι → ℕ) (M : Type) (enc : (ι → ℝ) → M) (dec : M → ι → ℝ) : Prop :=
  ∀ x : ι → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
    ∀ i, |(m i : ℝ) * (x i - dec (enc x) i)| ≤ 1/2

-- helpers
private theorem chooseBin (m : ℕ) (h : 0 < m) (y : ℝ) (hy : 0 ≤ y) (hu : y ≤ m) :
    ∃ k : Fin m, (k.val : ℝ) ≤ y ∧ y ≤ k.val + 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Nat.cast_succ] at hu
    by_cases g : (m : ℝ) ≤ y
    · exact ⟨⟨m,by omega⟩,g,hu⟩
    · have hp : 0 < m := Nat.cast_pos (α := ℝ) |>.mp (lt_of_le_of_lt hy (lt_of_not_ge g))
      obtain ⟨k,h1,h2⟩ := ih hp (le_of_not_ge g)
      exact ⟨⟨k.val,by omega⟩,h1,h2⟩

private def bin (m : ℕ) (hm : 0 < m) (t : ℝ) : Fin m :=
  if h : 0 ≤ t ∧ t ≤ 1 then
    (chooseBin m hm (m*t) (mul_nonneg (Nat.cast_nonneg _) h.1)
      (mul_le_of_le_one_right (Nat.cast_nonneg _) h.2)).choose
  else ⟨0,hm⟩

private theorem middle (m : ℕ) (hm : 0 < m) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) :
    |(m : ℝ) * (t - (((bin m hm t).val : ℝ)+1/2)/m)| ≤ 1/2 := by
  have hp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let z := chooseBin m hm (m*t) (mul_nonneg (Nat.cast_nonneg _) ht.1)
    (mul_le_of_le_one_right (Nat.cast_nonneg _) ht.2)
  have hc := z.choose_spec
  unfold bin
  rw [dite_eq_left ht, mul_sub, mul_div_cancel₀ _ hp.ne']
  exact abs_le.mpr ⟨by linarith [hc.1,hc.2],by linarith [hc.1,hc.2]⟩

private def mark {m : ℕ} (a : Fin m) : ℝ := (a.val : ℝ) / ((m : ℝ) - 1/2)

private theorem mark_in {m : ℕ} (a : Fin m) : 0 ≤ mark a ∧ mark a ≤ 1 := by
  have h : (a.val : ℝ) + 1 ≤ m := by exact_mod_cast a.isLt
  have pos : (0 : ℝ) < (m : ℝ) - 1/2 := by linarith [Nat.cast_nonneg (α := ℝ) a.val]
  exact ⟨div_nonneg (Nat.cast_nonneg _) pos.le,(div_le_iff₀ pos).mpr (by linarith)⟩

private theorem mark_sep {m : ℕ} (a b : Fin m) (h : a < b) :
    1 < (m : ℝ) * (mark b - mark a) := by
  have ha : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast (show a.val + 1 ≤ b.val from h)
  have hb : (b.val : ℝ) + 1 ≤ m := by exact_mod_cast b.isLt
  have hp : (0 : ℝ) < (m : ℝ) - 1/2 := by linarith [Nat.cast_nonneg (α := ℝ) b.val]
  unfold mark
  rw [← sub_div, ← mul_div_assoc, lt_div_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) m)]
-- end helpers

omit [Fintype ι] [DecidableEq ι] in
/-- All grids of the specified positive resolutions attain the information
bound, with no regularity restriction on the encoder or decoder. -/
theorem cubeUpper (m : ι → ℕ) (hm : ∀ i, 0 < m i) :
    ∃ enc : (ι → ℝ) → (∀ i, Fin (m i)), ∃ dec : (∀ i, Fin (m i)) → ι → ℝ,
      cubeCode m _ enc dec := by
  refine ⟨fun x i => bin (m i) (hm i) (x i),
    fun u i => ((u i).val + (1:ℝ)/2) / m i, ?_⟩
  intro x hx i
  exact middle _ (hm i) _ (hx i)

/-- The product lower bound applies even to encoders that jointly mix all
coordinates, including nonlinear and discontinuous encoders. -/
theorem cubeLower (m : ι → ℕ) (M : Type) [Fintype M]
    (enc : (ι → ℝ) → M) (dec : M → ι → ℝ) (h : cubeCode m M enc dec) :
    ∏ i, m i ≤ Fintype.card M := by
  let v (u : ∀ i, Fin (m i)) : ι → ℝ := fun i => mark (u i)
  have inj : Function.Injective (fun u => enc (v u)) := by
    intro a b hab
    change enc (v a) = enc (v b) at hab
    funext i
    have ha := abs_le.mp (h (v a) (fun j => mark_in _) i)
    have hb := abs_le.mp (h (v b) (fun j => mark_in _) i)
    rw [hab] at ha
    dsimp only [v] at ha hb
    rcases lt_trichotomy (a i) (b i) with hlt | eq | hgt
    · exfalso
      linarith [mark_sep _ _ hlt]
    · exact eq
    · exfalso
      linarith [mark_sep _ _ hgt]
  simpa only [Fintype.card_pi,Fintype.card_fin] using Fintype.card_le_of_injective _ inj

/-- On two observable jets at each of s orders, the grid with b to the
successive positive powers as resolutions has b raised to s(s+1) words. -/
theorem pairedWords (s b : ℕ) :
    Fintype.card (∀ i : Fin s × Bool, Fin (b^(i.1.val+1))) = b^(s*(s+1)) := by
  simp only [Fintype.card_pi,Fintype.card_fin,Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [ih, ← pow_add, ← pow_add]
    congr 1
    ring

end PhaseGrid
