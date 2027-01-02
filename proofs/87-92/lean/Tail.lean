/- Exact cross-products for the scalar checks at n = 3,...,99.
   Denominators are carried explicitly. Division by a fraction uses its
   positive numerator. A zero denominator invalidates a strict test. -/
namespace Tail
set_option maxHeartbeats 9000000
set_option maxRecDepth 30000
structure Fr where
  num : Int
  den : Nat
def N (n : Nat) : Fr := ⟨n,1⟩
def F (n d : Nat) : Fr := ⟨n,d⟩
instance : Add Fr := ⟨fun x y => ⟨x.num*y.den + y.num*x.den,x.den*y.den⟩⟩
instance : Sub Fr := ⟨fun x y => ⟨x.num*y.den - y.num*x.den,x.den*y.den⟩⟩
instance : Mul Fr := ⟨fun x y => ⟨x.num*y.num,x.den*y.den⟩⟩
instance : Div Fr := ⟨fun x y => ⟨x.num*y.den,x.den*y.num.toNat⟩⟩
def pow (x : Fr) (n : Nat) : Fr := ⟨x.num^n,x.den^n⟩
def lt (x y : Fr) : Bool :=
  decide (0 < x.den ∧ 0 < y.den ∧ x.num*y.den < y.num*x.den)
def small (x y : Fr) := if lt x y then x else y
def pospart (x : Fr) := if lt x (N 0) then N 0 else x

def row (m : Nat) : Bool :=
  let n := N m
  let b := F (m-1) m
  let c := pow (F m (m-1)) m
  let k := c - N 1
  let z := k/n
  let l := N 1+z
  let e := c-l
  let s := k/l
  let d := pow (F (2*(m-1)) (2*m-3)) (m-1)
  let g := N 1-z
  let t := F m (2*(m-1))
  let a := N 1-t/n
  let M := fun h => let y := N 1-h/n
                    c*pow y m - l*(N 1-h) - small (N 1) (d*pow y (m-1))
  let j := e/n + pospart (d-e)/t
  let lo := if m == 3 then F 23 54 else F 5 24
  let hi := if m == 3 then F 2 3 else if m == 4 then F 25 32 else F 11 8
  let trial := N 2-s+(N 2-N 4*s)/n+s*pow (N 1+s) 2/pow n 2
  -- T+2O+Q+(T+O)/(s-1) with g^(m-2) factored out.
  let mix := pow g (m-2) * (pow g 2 + N 2*k*g + N 2*n*(n-N 1)*pow z 2 +
                    (pow g 2+k*g)/(s-N 1))
  lt (N 1) s && lt s (F 7 4) && lt l (N 2) && lt e (N 2) &&
  lt (N 2*(d-N 1)) e && lt d (c/l) && lt (N 1) e && lt (N 0) trial &&
  lt (N 2) (n*(n-N 1)*pow z 2) && lt mix (N 1+k) &&
  lt l (c*pow a (m-1)) && lt (c*pow a (m-1)) (l+b/a) &&
  (if m == 3 then lt (N 0) (M t+F 1 30) && lt (N 0) (M (F 1 2)) &&
     lt (N 0) (M (F 9 10)) else lt (N 0) (M t)) &&
  lt (pow j 2) (pow b 2*c*lo/hi)

theorem scalars : (List.range 97).all (fun i => row (i+3)) = true := by decide +kernel
#print axioms Tail.scalars
end Tail
