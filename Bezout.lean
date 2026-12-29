module

public import Init
@[expose] public section
namespace PhaseCertificate
def scale (a : Nat) (xs : List Nat) := xs.map (fun x => a*x)
def add : List Nat → List Nat → List Nat
 | [], b => b
 | a, [] => a
 | x::xs, y::ys => (x+y)::add xs ys
def mul (xs : List Nat) : List Nat → List Nat
 | [] => []
 | a::tail => add (scale a xs) (0::mul xs tail)
def check (x y u v : List Nat) :=
 (add (mul x u) (mul y v)).map (fun a => a%10009)
theorem coeffs3 : check [825] [9184] [4683] [0] = [1] := by rfl
#print axioms coeffs3
theorem coeffs4 : check [4790, 2292, 653] [7581, 7717, 653] [8283, 2779] [5899, 7230] = [1, 0, 0, 0] := by rfl
#print axioms coeffs4
theorem coeffs5 : check [1391, 6122, 6116, 7432, 352, 1132, 6094] [3057, 639, 579, 6342, 6800, 1132, 3915] [1143, 7382, 2548, 2755, 3283, 4093] [1392, 4535, 8150, 532, 7149, 4093] = [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by rfl
#print axioms coeffs5
theorem coeffs6 : check [355, 2146, 6387, 8999, 1836, 8642, 7148, 2267, 5082, 6359, 1505, 3029] [9653, 6958, 9005, 5363, 1712, 4352, 8215, 7295, 9725, 9418, 3779, 3029] [2344, 4556, 4274, 1459, 6703, 8444, 160, 9660, 7264, 7058, 2362] [1016, 519, 4360, 5094, 3989, 5954, 1763, 3336, 90, 5210, 7647] = [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by rfl
#print axioms coeffs6
end PhaseCertificate
