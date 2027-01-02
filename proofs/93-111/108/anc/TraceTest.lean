import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.Int.Defs
namespace TraceTest
-- Product of character factors, evaluated at a defining trace x.
def test (p n x : ℤ) : ℕ → ℤ
  | 0 => 1
  | k+1 => test p n x k * (x - n + p * (k+1 : ℕ))
def factorial : ℕ → ℤ
  | 0 => 1
  | k+1 => factorial k * (k+1 : ℕ)

theorem identity (p n : ℤ) (k : ℕ) :
    test p n n k = p ^ k * factorial k := by
  induction k with
  | zero => simp [test, factorial]
  | succ k ih => rw [test, factorial, ih, pow_succ]; ring

theorem zero_at_packet (p n : ℤ) (k j : ℕ) (lo : 0 < j) (hi : j ≤ k) :
    test p n (n-p*j) k = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [test]
    by_cases h : j ≤ k
    · rw [ih h, zero_mul]
    · have hj : j = k+1 := by omega
      rw [hj]
      ring
#print axioms identity
#print axioms zero_at_packet
end TraceTest
