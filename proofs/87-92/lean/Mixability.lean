/- Unscaled density g(x)=(3/1000+x)(1-100x/351)^4.
   All polynomial coefficients are multiplied by 840*1000*351^4. -/
namespace Mixability
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def fact : Nat → Nat
| 0 => 1
| n+1 => (n+1)*fact n
def bin (n j : Nat) : Int :=
  if j ≤ n then (fact n / (fact j * fact (n-j)) : Nat) else 0
def sigma (m : Nat) (f : Nat → Int) := ((List.range (m+1)).map f).sum
def poly (j : Nat) : Int := bin 4 j * (-100)^j * 351^(4-j)
def density (j : Nat) : Int :=
  840*(3*poly j + if j = 0 then 0 else 1000*poly (j-1))

def moment (k : Nat) : Int := sigma 5 fun j =>
  density j * 3^(j+1+k) / (j+1+k : Nat)
def Z := moment 0
def M := moment 1
def put (j : Nat) : Int :=
  if j < 2 then 0 else density (j-2) / ((j-1 : Nat)*j : Nat)
def h := 2*Z

def D (j : Nat) : Int :=
  2 * (sigma 7 fun i =>
    put i * bin i j * (3*M)^(i-j) * (-Z)^j * h^(7-i)) +
  h^7 * ((if j = 0 then -M else if j = 1 then Z else 0) - put j)

-- Numerator, with common denominator 105*h^7, for the scaled basis.
def weight (i : Nat) : Int :=
  sigma i fun j => 3^j * D j * bin i j * (105 / bin 7 j)
def evalPut (u v : Int) : Int := sigma 7 fun j => put j * u^j * v^(7-j)

def U := Z
def V := 200*Z
def threshold := 600*M-2*Z
def gap := M*V^7-threshold*Z*V^6+evalPut threshold V-evalPut U V

theorem certificate :
    0 < Z ∧ Z < M ∧ M < 2*Z ∧ M*360841878082=360847483023*Z ∧
    2*U < threshold ∧ threshold < 3*V ∧
    (List.range 8).all (fun i => decide (0 < weight i)) = true ∧
    10^9*gap > 23*Z*V^7 := by decide +kernel
#print axioms Mixability.certificate
end Mixability
