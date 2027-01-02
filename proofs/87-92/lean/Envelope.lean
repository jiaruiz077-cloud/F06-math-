import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
open Finset
namespace Envelope
/-- Strict upper bound for a finite average, including zero weights. -/
theorem average_lt {n : ℕ} (w f : ℕ → ℝ) (cap : ℝ)
    (hw : ∀ i ∈ range (n+1), 0 ≤ w i)
    (total : ∑ i ∈ range (n+1), w i = 1)
    (hf : ∀ i ∈ range (n+1), f i < cap) :
    ∑ i ∈ range (n+1), w i * f i < cap :=
  have hpos : ∃ i ∈ range (n+1), 0 < w i :=
    Classical.byContradiction fun h =>
      not_lt_of_ge (Finset.sum_nonpos (fun i hi => le_of_not_gt
        (fun hp => h ⟨i,hi,hp⟩))) (total.symm ▸ zero_lt_one : (0 : ℝ) < ∑ i ∈ range (n+1), w i)
  calc
    _ < ∑ i ∈ range (n+1), w i * cap :=
      Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (hf i hi).le (hw i hi))
        (hpos.elim fun i hv =>
          ⟨i,hv.1,mul_lt_mul_of_pos_left (hf i hv.1) hv.2⟩)
    _ = cap := (sum_mul _ w cap).symm.trans
      ((congrArg (· * cap) total).trans (one_mul cap))
#print axioms Envelope.average_lt
/-- Applies to all real interpolation parameters, not just the grid. -/
theorem bernstein_lt (n : ℕ) (b : ℕ → ℝ) (u z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hb : ∀ i ∈ range (n+1), b i < u) :
    ∑ i ∈ range (n+1), z^i * (1-z)^(n-i) * ↑(n.choose i) * b i < u :=
  average_lt (n := n) (fun i => z^i * (1-z)^(n-i) * ↑(n.choose i)) b u
    (fun i _ => mul_nonneg (mul_nonneg (pow_nonneg hz i)
      (pow_nonneg (sub_nonneg.mpr hz') _)) (Nat.cast_nonneg _))
    ((add_pow z (1-z) n).symm.trans
      ((congrArg (· ^ n) (add_sub_cancel z 1)).trans (one_pow n))) hb
#print axioms Envelope.bernstein_lt
/-- The binary-law reduction, with no rationality condition. -/
theorem binary_drop (p a l r j : ℝ) (hn : 7*p < a)
    (hl : 0 ≤ l) (hp : l ≤ p) (ha : 0 < a) (hr : l < r)
    (hh : a ≤ j*r+(7-j)*l) :
    (p-l)/(r-l) ≤ j*p/a :=
  (div_le_div_iff₀ (sub_pos.mpr hr) ha).mpr (by
    linarith only [mul_le_mul_of_nonneg_left hh (hl.trans hp),
      mul_le_mul_of_nonneg_left hn.le hl])
#print axioms Envelope.binary_drop
/-- Coupling obstruction for one triple, evaluated pointwise.
    Probability only enters afterwards by taking expectations. -/
theorem stop_loss (x y z u t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ht : 2*u ≤ t) (hs : x+y+z = t+2*u) :
    max (x-t) 0 + max (y-t) 0 + max (z-t) 0 ≤
    max (u-x) 0 + max (u-y) 0 + max (u-z) 0 := by
  grind
#print axioms Envelope.stop_loss
/-- Scalar update used for each sign in the deterministic selection proof. -/
theorem barrier_update (s h u v : ℝ) (hh : 0 < h) (hs : 31*h ≤ s)
    (hu : 0 ≤ u) (hv : v ≤ 16*u) :
    (1+v)/s ≤ (1+u)/h :=
  have hs' : 0 < s := by linarith only [hh, hs]
  (div_le_div_iff₀ hs' hh).mpr (by
    linarith only [hh,hs,mul_le_mul_of_nonneg_right hv hh.le,
      mul_le_mul_of_nonneg_right hs hu,mul_nonneg hh.le hu])
#print axioms Envelope.barrier_update
/-- The compression exponent in the small-rank regime. -/
theorem small_rank (a t v : ℝ) (t0 : 0 ≤ t) (lo : t ≤ 2*a) :
    a*t ≤ 2*(a*t-t*v+v^2) := by
  linarith only [sq_nonneg (2*v-t),mul_le_mul_of_nonneg_right lo t0]
#print axioms Envelope.small_rank
/-- The corresponding large-rank regime. -/
theorem large_rank (a t v : ℝ) (hi : 2*a ≤ t) (va : v ≤ a) :
    a^2 ≤ a*t-t*v+v^2 := by
  linarith only [sq_nonneg (a-v),mul_nonneg (sub_nonneg.mpr va) (sub_nonneg.mpr hi)]
#print axioms Envelope.large_rank
/-- A known lower bound L for the low atom. In the one-high case
    take L = (a-1)/6. The other six cases have L = 0. -/
theorem binary_cut (p a L l r j : ℝ) (hn : 7*p < a)
    (hl : L ≤ l) (hp : l ≤ p) (hr : l < r) (ha : 0 < a-7*L)
    (hh : a ≤ j*r+(7-j)*l) :
    (p-l)/(r-l) ≤ j*(p-L)/(a-7*L) :=
  (div_le_div_iff₀ (sub_pos.mpr hr) ha).mpr (by
    linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr (hl.trans hp)),
      mul_le_mul_of_nonneg_right hn.le (sub_nonneg.mpr hl)])
#print axioms Envelope.binary_cut
end Envelope
