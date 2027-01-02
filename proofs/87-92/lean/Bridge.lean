import Seven
import Envelope
import Mathlib.Tactic.NormNum

/- A bridge between the integer cut tables and real Bernstein polynomials. -/
open Finset Seven
namespace Bridge
noncomputable section
def coeff (total bad : Nat) : ℝ := ((total:ℝ) - bad) / total
def cap : ℝ := 11494549 / 200000000

theorem coeff_lt (n b : Nat) (hn : 0 < n)
    (h : 188505451 * n < 200000000 * b) : coeff n b < cap := by
  apply (div_lt_div_iff₀ (Nat.cast_pos.mpr hn) (by norm_num : (0:ℝ) < 200000000)).mpr
  linarith only [show (188505451 : ℝ) * n < 200000000 * b by exact_mod_cast h]
#print axioms Bridge.coeff_lt

def terms (h k u v U V i : Nat) : ℝ :=
  let x := law h k u v
  let y := law h k U V
  let l := 7-i
  let r := (A*k-1)/(Q*h)
  let t := (D*k-1)/(Q*h)
  let bad := under x y l i r + l*x.one*under x y (l-1) i t + i*y.one*under x y l (i-1) t
  coeff (x.den^l*y.den^i) bad

def Below (h k u v U V : Nat) : Prop :=
  ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
    ∑ i ∈ range 8, z^i * (1-z)^(7-i) * ↑(Nat.choose 7 i) * terms h k u v U V i < cap

theorem interval (h k u v U V : Nat) (he : edge h k u v U V = true) : Below h k u v U V :=
  fun z hz hz' => Envelope.bernstein_lt 7 _ _ z hz hz' (fun i hi => by
    simp only [edge, Bool.and_eq_true, List.all_eq_true] at he
    exact coeff_lt _ _ (mul_pos
      (pow_pos ((of_decide_eq_true he.1.1.1).2.2.2.1) _)
      (pow_pos ((of_decide_eq_true he.1.1.2).2.2.2.1) _))
      (of_decide_eq_true (he.2 i (List.mem_range.mpr (Finset.mem_range.mp hi)))))
#print axioms Bridge.interval

def Three (h k : Nat) : Prop :=
  Below h k (P*k-Q*h) (Q*(k-h)) 1 50 ∧ Below h k 1 50 5001 250000 ∧
  Below h k 5001 250000 P Q

theorem three (h k : Nat) (hr : row h k = true) : Three h k := by
  simp only [row,Bool.and_eq_true] at hr
  exact ⟨interval _ _ _ _ _ _ hr.1.1, interval _ _ _ _ _ _ hr.1.2, interval _ _ _ _ _ _ hr.2⟩
#print axioms Bridge.three

/-- Strict separation from the displayed real ceiling for all 36 polynomials. -/
theorem all_cuts :
    (∀ j : ℕ, j < 6 → Three D (Q * (j+1)) ∧ Three A (Q * (j+2))) ∧
    cap < (wins:ℝ) / 50^7 := by
  have ht := Seven.ternary
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at ht
  refine ⟨fun j hj => ⟨three _ _ (ht.1 j hj),three _ _ (ht.2 j hj)⟩,
    (div_lt_div_iff₀ (by norm_num : (0:ℝ) < 200000000) (by norm_num : (0:ℝ) < 50^7)).mpr ?_⟩
  exact_mod_cast (show 11494549 * 50^7 < wins * 200000000 from
    (Nat.mul_comm 200000000 wins) ▸ Seven.witness.2.2.2.2.2.2.2.2)
#print axioms Bridge.all_cuts
end
end Bridge
