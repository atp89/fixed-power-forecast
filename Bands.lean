module

public import Init
@[expose] public section
namespace Bands

-- Three possible horizontal frequency multiplicities.
theorem horizontal (s a b c x y z : Nat)
    (hs : 0<s) (_ha : 1≤a ∧ a≤3) (_hb : 1≤b ∧ b≤3) (hc : 1≤c ∧ c≤3)
    (hx : 10*s≤x ∧ x<12*s) (hy : 10*s≤y ∧ y<12*s)
    (hz : 10*s≤z ∧ z<12*s) (h : a*x+b*y=c*z) : a+b=c := by
  have p := Nat.add_le_add (Nat.mul_le_mul_left a hx.1) (Nat.mul_le_mul_left b hy.1)
  have q := Nat.add_le_add (Nat.mul_le_mul_left a (Nat.le_of_lt hx.2)) (Nat.mul_le_mul_left b (Nat.le_of_lt hy.2))
  rw [h, ← Nat.add_mul, ← Nat.mul_assoc] at p q
  have l := Nat.mul_le_mul_left c hz.1
  have u := Nat.mul_le_mul_left c (Nat.le_of_lt hz.2)
  rw [← Nat.mul_assoc] at l u
  by_cases hlt : a+b<c
  · have r : (a+b)*12 < c*10 := by omega
    have d := Nat.mul_lt_mul_of_pos_right r hs
    omega
  · by_cases eq : a+b=c
    · exact eq
    · have r : c*12 < (a+b)*10 := by omega
      have d := Nat.mul_lt_mul_of_pos_right r hs
      omega

-- One or two nonzero vertical coordinates give disjoint intervals.
theorem vertical (s L n x y z : Nat) (hs : 1≤s) (hn : n<L)
    (hx : 10*s*L ≤ x+n) (hy : 10*s*L ≤ y+n)
    (hz : z < 12*s*L) : z < x+y := by
  have h := Nat.mul_le_mul_right L hs
  rw [Nat.one_mul] at h
  rw [Nat.mul_assoc] at hx hy hz
  omega

theorem triad (d : Nat) : 45*5^d < 1+80*10^d := by
  have h : 5^d ≤ 10^d := by
    induction d with
    | zero => decide
    | succ d ih =>
      rw [Nat.pow_succ, Nat.pow_succ]
      omega
  omega

def coeff : Nat → Nat
 | 0 => 0
 | d+1 => 16*coeff d + 2^d * (1+80*10^d - 45*5^d)
theorem pos (d : Nat) : 0 < coeff (d+1) := by
  have h : 0 < 1+80*10^d - 45*5^d := Nat.sub_pos_of_lt (triad d)
  have hp : 0 < 2^d := Nat.pow_pos (by decide)
  rw [coeff]
  have z := Nat.mul_pos hp h
  omega

-- The leading moment row rank is limited by the three possible frequency shapes.
-- This checks the finite list of squared lengths, not the general factorization.
def len (b : Nat) : Nat := 64+b*b
theorem shapes (b : Nat) (hb : 1≤b ∧ b<4) :
    (len b,len (8-b)) = (65,113) ∨ (len b,len (8-b)) = (68,100) ∨
    (len b,len (8-b)) = (73,89) := by
  have h : b=1 ∨ b=2 ∨ b=3 := by omega
  rcases h with h | h | h <;> subst b <;> decide

#print axioms horizontal
#print axioms vertical
#print axioms triad
#print axioms pos
#print axioms shapes
end Bands
