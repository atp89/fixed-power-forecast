module

public import Init

@[expose] public section
namespace Repair

-- The entries are the four rows extracted from the two blind failures, with
-- denominators cleared separately in each entire row before taking columns.
def det3 (a b c d e f g h i : Int) : Int :=
  a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)
def det4 (a b c d e f g h i j k l m n o p : Int) : Int :=
  a*det3 f g h j k l n o p - b*det3 e g h i k l m o p +
  c*det3 e f h i j l m n p - d*det3 e f g i j k m n o

theorem failed16 : det4
    (-314327520) 34925280 0 0
    195737936396653586520 (-21748659599628176280) 0 0
    0 0 16577735983276104 (-333063508956360)
    (-10865606630414906247802427104365270) (-880566405199007335457104851718830) (-2188319177925599019853969817222393376) (-5915017427313114390671074302160350)
    = 0 := by decide +kernel
#print axioms failed16

theorem pivot16 : det4
    (-314327520) 34925280 (-322437573) 0
    195737936396653586520 (-21748659599628176280) 15806888497265661531 0
    0 0 0 16577735983276104
    (-10865606630414906247802427104365270) (-880566405199007335457104851718830) 6497126081444981136713483494003590 (-2188319177925599019853969817222393376)
    ≠ 0 := by decide +kernel
#print axioms pivot16

theorem failed17 : det4
    11568252124 2540921760 0 0
    (-309450744317) (-176594062320) 0 0
    0 0 115731986100460800 29336237237549534544
    7077362871115437338406729904 12689758881101435551974885888 (-1198088892377099857949724000) (-303696680258627395159969892070)
    = 0 := by decide +kernel
#print axioms failed17

theorem pivot17 : det4
    11568252124 2540921760 (-5227182240) 0
    (-309450744317) (-176594062320) 133946544900 0
    0 0 0 115731986100460800
    7077362871115437338406729904 12689758881101435551974885888 (-2994754470168957854298120096) (-1198088892377099857949724000)
    ≠ 0 := by decide +kernel
#print axioms pivot17

-- One more Taylor order adds the same pair of output coordinates.
def dim : Nat → Nat
 | 0 => 0
 | s+1 => dim s + 2
def width : Nat → Nat
 | 0 => 0
 | s+1 => width s + dim s + 2
theorem dim_value (s : Nat) : dim s = 2*s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [dim, ih]; omega
theorem width_value (s : Nat) : width s = s*(s+1) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [width, ih, dim_value, Nat.succ_mul s (s+1+1), Nat.mul_succ s (s+1)]
    omega
theorem moment_loss (j k f : Int)
    (h : (f=0 ∧ 2≤k) ∨ (1≤f ∧ 1≤k)) :
    2 + 2*(j-k-f) + k - (if f=0 then 1 else 0) < 2*j := by
  split <;> omega
theorem injection_loss (j k f : Int) (hk : 1≤k) (hf : 0≤f) (h : k≠1 ∨ f≠0) :
    2*(j-k-f) + (k-1) - 2 < 2*j-4 := by omega
#print axioms dim_value
#print axioms width_value
#print axioms moment_loss
#print axioms injection_loss
end Repair
