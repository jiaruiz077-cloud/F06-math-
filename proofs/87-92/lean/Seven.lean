/- Integer certificate for a seven-summand lower-tail comparison.
   All weights below are nonnegative integer numerators. No floating point. -/
namespace Seven
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

-- Reflected threshold A/Q, mean P/Q. Use Q = 375000000.
def Q : Nat := 375000000
def A : Nat := 437499965
def P : Nat := 12499999
def D : Nat := A - Q

-- A level h/k in the reflected variable. Endpoint laws put mass
-- u/v at 1, (P/Q - u/v)k/h at h/k and the remaining mass at zero.
structure Law where
  one : Nat
  mid : Nat
  zero : Nat
  den : Nat

def law (h k u v : Nat) : Law :=
  let t := Q * v * h
  let x := u * Q * h
  let y := (P*v-Q*u)*k
  ⟨x,y,t-x-y,t⟩

def valid (h k u v : Nat) : Bool :=
  let l := law h k u v
  decide (0 < h ∧ h < k ∧ 0 < v ∧ 0 < l.den ∧ l.one+l.mid+l.zero=l.den ∧
          (k*l.one+h*l.mid)*Q=k*l.den*P)

def choose (n j : Nat) : Nat :=
  if j ≤ n then fac n / (fac j * fac (n-j)) else 0
where
  fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fac n

def binWeight (n j u v : Nat) := choose n j * u^j * v^(n-j)

-- Failed outcomes have zero or one unit label, and at most
-- r middle labels. The two blocks have left and right endpoint laws.
def under (x y : Law) (l m r : Nat) : Nat :=
  ((List.range (min l r+1)).map fun j =>
    binWeight l j x.mid x.zero *
      ((List.range (min m (r-j)+1)).map fun b => binWeight m b y.mid y.zero).sum).sum

def check (h k u v U V m : Nat) : Bool :=
  let x := law h k u v
  let y := law h k U V
  let l := 7-m
  let r := (A*k-1)/(Q*h)
  let t := (D*k-1)/(Q*h)
  let bad := under x y l m r + l*x.one*under x y (l-1) m t + m*y.one*under x y l (m-1) t
  decide ((200000000-11494549)*(x.den^l*y.den^m) < 200000000*bad)

def edge (h k u v U V : Nat) : Bool :=
  valid h k u v && valid h k U V && decide (u*V ≤ U*v) &&
  (List.range 8).all (check h k u v U V)

def row (h k : Nat) : Bool :=
  let u := P*k-Q*h
  let v := Q*(k-h)
  edge h k u v 1 50 && edge h k 1 50 5001 250000 && edge h k 5001 250000 P Q
-- The two families of breakpoints. At g=1 high draw the cut is D/jQ;
-- at g=0 it is A/jQ. Three intervals and eight coefficients per cut.
theorem ternary :
    ((List.range 6).all (fun j => row D (Q * (j+1))) &&
     (List.range 6).all (fun j => row A (Q * (j+2)))) = true := by decide +kernel
#print axioms Seven.ternary
def binCase (k x y : Nat) : Bool :=
  let hit := ((List.range 8).map (fun j => if k ≤ j then binWeight 7 j x (y-x) else 0)).sum
  decide (0 < y ∧ x ≤ y ∧ 1000*hit < 57*y^7)

theorem binary :
    (binCase 1 (6*P-D) (6*Q-D) &&
       (List.range 6).all (fun j => binCase (j+2) ((j+2)*P) A)) = true := by decide +kernel
#print axioms Seven.binary
def B : Nat := 62499995
def C : Nat := 374999970

-- Sum of weights of winning words over an alphabet with weights (45,4,1).
def wins : Nat :=
  ((List.range 8).map fun i =>
     ((List.range (8-i)).map fun j =>
        if A ≤ i*C+j*B then
          choose 7 i * choose (7-i) j * 4^j * 45^(7-i-j)
        else 0).sum).sum

theorem witness : 0 < B ∧ B < C ∧ C < Q ∧
    C+4*B = 50*P ∧ Q-P = 362500001 ∧
    7*Q = A + 5*437500007 ∧ 7*P < A ∧
    10^13*wins = 574727477248*50^7 ∧
    200000000*wins > 11494549*50^7 := by decide +kernel
#print axioms Seven.witness
end Seven
