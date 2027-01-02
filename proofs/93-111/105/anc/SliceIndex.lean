import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
namespace SliceIndex
-- Divide the size of the r-dimensional box by the order of its diagonal subgroup.
theorem diagonal (m g d j : ℕ) (h : m = d*g) (hd : 0 < d) :
    m^(j+1) / d = m^j*g := by
  have he : m^(j+1) = (m^j*g)*d := by rw [h]; ring
  rw [he,Nat.mul_div_cancel _ hd]

-- The quadratic factorization used on each unit circle.
theorem factor (r z : ℝ) (hr : r ≠ 0) :
    (r-1/r)^2+2-2*z = r^2*(1-2*z/r^2+1/r^4) := by
  field_simp
  ring

-- Recover the deleted rows in t independent blocks.
theorem cancel_gram (s t r p q v : ℕ) (hs : 0 < s)
    (h : s^t*v*q = s^(2*t)*p^r) : v*q = s^t*p^r := by
  have h2 : 2*t = t+t := by omega
  rw [h2,Nat.pow_add,Nat.mul_assoc,Nat.mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hs) h

end SliceIndex
#print axioms SliceIndex.diagonal
#print axioms SliceIndex.factor
#print axioms SliceIndex.cancel_gram
