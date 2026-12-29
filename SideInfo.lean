module

public import Init
@[expose] public section
namespace SideInfo
-- s = r-2; u is the rank of the unresolved level-zero projection;
-- v is the dimension left at level one after fixing those level-zero coordinates.
def dims (s u v : Nat) := 2*s+u+v
def rate (s u v : Nat) := s*(s+1)+(s+2)*u+(s+1)*v
theorem rankcost (s u v k : Nat) (h : u+v+k=3) :
    dims s u v + k + 1 = 2*(s+2) := by unfold dims; omega
theorem raw (s : Nat) : rate s 2 1 = (s+2)*(s+2)+1 := by
  unfold rate
  rw [Nat.mul_add s s 1, Nat.mul_add (s+2) s 2, Nat.add_mul s 2 s]
  omega
theorem rebate (s : Nat) : rate s 0 0 + (3*(s+2)-1) = rate s 2 1 := by
  unfold rate
  omega
theorem sensor_choice (s : Nat) :
    dims s 0 1 = dims s 1 0 ∧ rate s 0 1 + 1 = rate s 1 0 := by
  unfold rate dims
  omega
theorem moment_pivot : (128-80)*(80-73)*(128-73) = 18480 := by decide
-- Order 4. Each over the same family. Mesh exponents are different at equal dimension.
theorem example4 : (dims 2 0 1, rate 2 0 1) = (5,9) ∧
                   (dims 2 1 0, rate 2 1 0) = (5,10) := by decide
#print axioms raw
#print axioms sensor_choice
#print axioms rankcost
#print axioms rebate
#print axioms example4
#print axioms moment_pivot
end SideInfo
