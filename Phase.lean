module

public import Mathlib.Tactic.NormNum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace Phase

-- s=r-2. At each new order every preceding mesh exponent increases by one.
def rank : ℕ → ℕ
 | 0 => 0
 | s+1 => rank s + 2
def exponent : ℕ → ℕ
 | 0 => 0
 | s+1 => exponent s + rank s + 2

theorem dimension (s : ℕ) : rank s = 2*s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [rank, ih]; omega

theorem bits (s : ℕ) : exponent s = s*(s+1) := by
  induction s with
  | zero => rfl
  | succ s ih => rw [exponent, ih, dimension]; ring

theorem triad_sign (d : ℕ) :
    0 < (1:ℝ) + 80*10^d - 45*5^d := by
  have a : (5:ℝ)^d ≤ 10^d := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ, pow_succ]
      have hp : (0:ℝ) ≤ 5^d := by positivity
      linarith
  have hp : (0:ℝ) ≤ 5^d := by positivity
  linarith

-- Recursion for the scaled coefficient of the two-ordering moment triad.
noncomputable def coeff : ℕ → ℝ
  | 0 => 0
  | d+1 => 16 * coeff d + 2^d * (1 + 80*10^d - 45*5^d)
theorem coeff_pos (d : ℕ) : 0 < coeff (d+1) := by
  induction d with
  | zero => norm_num [coeff]
  | succ d ih =>
    rw [coeff]
    exact add_pos (mul_pos (by norm_num) ih) (mul_pos (by positivity) (triad_sign _))

theorem inj_balance (ν n u v : ℝ) (hv : 0 < ν)
    (e : u=0) (z : n^2*u-2*ν*v=0) : u=0 ∧ v=0 := by
  subst u
  constructor
  · rfl
  · have eq : ν*v=0 := by linarith
    exact (mul_eq_zero.mp eq).resolve_left (ne_of_gt hv)

theorem phase_minor :
   (-1/40:ℝ) * (734712/45305) = -91839/226525 := by norm_num

-- Includes both non-viscous and thermal contributions to the second Taylor coefficient.
theorem spread_split (ν D S T I : ℝ) (hD : 0 < D) :
    I + 4*ν^2*T - D*(2*ν*S/D)^2 =
       I + 4*ν^2*(T-S^2/D) := by
  have nz : D ≠ 0 := ne_of_gt hD
  field_simp
  ring

-- If the data are fixed at t=0, any common scalar prediction has this two-point obstruction.
theorem gap (u v e y : ℝ) (hu : u-y ≤ e) (hv : y-v ≤ e) : u-v ≤ 2*e := by
  linarith

-- No phase variation in pure heat. Signed exponents allow j=1 and negative powers.
theorem moment_loss (j k f : ℤ)
    (h : (f=0 ∧ 2≤k) ∨ (1≤f ∧ 1≤k)) :
    2 + 2*(j-k-f) + k - (if f=0 then 1 else 0) < 2*j := by
  split <;> omega
theorem injection_loss (j k f : ℤ) (hk : 1≤k) (hf : 0≤f) (h : k≠1 ∨ f≠0) :
    2*(j-k-f) + (k-1) - 2 < 2*j-4 := by omega

-- Take bands L*b with b in [10s,12s). Only exact horizontal multiplicity sums survive.
theorem band_sep (s a b c x y z : ℤ)
    (hs : 0<s) (ha : 1≤a ∧ a≤3) (hb : 1≤b ∧ b≤3) (hc : 1≤c ∧ c≤3)
    (hx : 10*s≤x ∧ x<12*s) (hy : 10*s≤y ∧ y<12*s)
    (hz : 10*s≤z ∧ z<12*s) (h : a*x+b*y=c*z) : a+b=c := by
  have l : (a+b)*10*s ≤ a*x+b*y := by nlinarith [mul_nonneg (by omega : 0≤a) (by omega : 0≤x-10*s), mul_nonneg (by omega : 0≤b) (by omega : 0≤y-10*s)]
  have u : a*x+b*y ≤ (a+b)*12*s := by nlinarith [mul_nonneg (by omega : 0≤a) (by omega : 0≤12*s-x),mul_nonneg (by omega : 0≤b) (by omega : 0≤12*s-y)]
  by_cases hlt : a+b<c
  · have r : 12*(a+b) < 10*c := by omega
    have d := mul_lt_mul_of_pos_right r hs
    nlinarith [mul_nonneg (by omega : 0≤c) (by omega : 0≤z-10*s)]
  · by_cases eq : a+b=c
    · exact eq
    · have r : 12*c < 10*(a+b) := by omega
      have d := mul_lt_mul_of_pos_right r hs
      nlinarith [mul_nonneg (by omega : 0≤c) (by omega : 0≤12*s-z)]

#print axioms dimension
#print axioms bits
#print axioms coeff_pos
#print axioms inj_balance
#print axioms phase_minor
#print axioms spread_split
#print axioms gap
#print axioms moment_loss
#print axioms injection_loss
#print axioms band_sep
end Phase
