/- Finite part of the Johnson scheme spectral comparison. -/
namespace Johnson
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

def factorial : Nat → Nat
 | 0 => 1
 | n+1 => (n+1)*factorial n

def bin (n j : Nat) : Nat :=
  if j ≤ n then factorial n / (factorial j * factorial (n-j)) else 0

def E (d e x i : Nat) : Int :=
  ((List.range (min x i+1)).map fun j =>
    (-1 : Int)^j * (bin i j : Int) * (bin (d-i) (x-j) : Int) *
      (bin (e-i) (x-j) : Int)).sum

def check (d e x : Nat) : Bool :=
  let a := (E d e x 1).natAbs
  let b := (E d e x 2).natAbs
  let c := (d: Int)*e-((d: Int)+e)*x
  (List.range (d-2)).all (fun j => decide ((E d e x (j+3)).natAbs ≤ max a b)) &&
    decide ((d: Int)*e*E d e x 1 = c*E d e x 0) &&
    decide ((4*c.natAbs ≥ d+e ∧ a < b) ↔ (d = 3 ∧ e = 9 ∧ x = 2))

def block (d : Nat) : Bool :=
  (List.range (24-d)).all fun j =>
    (List.range d).all fun x => check d (j+d) (x+1)

theorem finite_comparison :
    (List.range 7).all (fun i => block (i+2)) = true := by decide +kernel
#print axioms Johnson.finite_comparison
end Johnson
