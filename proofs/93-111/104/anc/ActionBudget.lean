import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
open Finset
namespace F06.Blackwell
variable {X Y S A : Type} [Fintype X] [Fintype Y] [Fintype S] [DecidableEq Y]

/-- Expected payoff of a deterministic rule, with the prior in the joint array. -/
def payoff {I : Type} [Fintype I] (P : I → S → ℝ) (U : A → S → ℝ) (d : I → A) :=
  ∑ i, ∑ s, P i s * U (d i) s

/-- Keep the vacated row as a zero row. -/
def collapse (f : Y → Y) (D : Y → S → ℝ) (y : Y) (s : S) :=
  ∑ z, if f z = y then D z s else 0

def joinRows (i j z : Y) := if z = j then i else z

def CanSimulate (P : X → S → ℝ) (Q : Y → S → ℝ) : Prop :=
  ∃ K : Y → X → ℝ, (∀ y x, 0 ≤ K y x) ∧ (∀ x, ∑ y, K y x = 1) ∧
    ∀ y s, Q y s = ∑ x, K y x * P x s

theorem collapsed_payoff (D : Y → S → ℝ) (U : A → S → ℝ) (d : Y → A)
    (f : Y → Y) (h : ∀ z, d (f z) = d z) :
    payoff (collapse f D) U d = payoff D U d :=
  calc
    _ = ∑ y, ∑ z, ∑ s, (if f z = y then D z s else 0) * U (d y) s :=
      sum_congr rfl (fun y _ => (show
        (∑ s, collapse f D y s * U (d y) s) =
          ∑ s, ∑ z, (if f z = y then D z s else 0) * U (d y) s from
        sum_congr rfl (fun s _ => sum_mul _ _ _)).trans sum_comm)
    _ = ∑ z, ∑ y, ∑ s, (if f z = y then D z s else 0) * U (d y) s := sum_comm
    _ = payoff D U d :=
      sum_congr rfl (fun z _ =>
        (sum_comm (f := fun y s => (if f z = y then D z s else 0) * U (d y) s)).trans
          (sum_congr rfl (fun s _ => by simp [ite_mul, h])))

omit [DecidableEq Y] in
/-- A random simulation is no better than choosing a best pure action after each signal. -/
theorem simulation_payoff [Fintype A] [Nonempty A] (P : X → S → ℝ)
    (Q : Y → S → ℝ) (U : A → S → ℝ) (d : Y → A) (h : CanSimulate P Q) :
    ∃ g : X → A, payoff Q U d ≤ payoff P U g :=
  let ⟨K, pos, mass, eq⟩ := h
  let v (x : X) (a : A) := ∑ s, P x s * U a s
  have best (x : X) := exists_max_image univ (v x) univ_nonempty
  let g (x : X) : A := Classical.choose (best x)
  have optimal (x : X) (a : A) : v x a ≤ v x (g x) :=
    (Classical.choose_spec (best x)).2 a (mem_univ a)
  have row (y : Y) : (∑ s, Q y s * U (d y) s) = ∑ x, K y x * v x (d y) :=
    calc
      _ = ∑ s, ∑ x, (K y x * P x s) * U (d y) s :=
        sum_congr rfl (fun s _ => (congrArg (· * U (d y) s) (eq y s)).trans (sum_mul _ _ _))
      _ = ∑ x, ∑ s, (K y x * P x s) * U (d y) s := sum_comm
      _ = _ := sum_congr rfl (fun x _ =>
        (sum_congr rfl (fun s _ => mul_assoc (K y x) (P x s) (U (d y) s))).trans
          (mul_sum _ _ _).symm)
  ⟨g, calc
      payoff Q U d = ∑ y, ∑ x, K y x * v x (d y) := sum_congr rfl (fun y _ => row y)
      _ = ∑ x, ∑ y, K y x * v x (d y) := sum_comm
      _ ≤ ∑ x, ∑ y, K y x * v x (g x) :=
        sum_le_sum (fun x _ => sum_le_sum (fun y _ =>
          mul_le_mul_of_nonneg_left (optimal x (d y)) (pos y x)))
      _ = payoff P U g :=
        sum_congr rfl (fun x _ => (sum_mul univ (fun y => K y x) (v x (g x))).symm.trans
          ((congrArg (· * v x (g x)) (mass x)).trans (one_mul _)))⟩

/-- A separate kernel for each pair suffices, as soon as the rival has more
    signals than the number of possible actions. -/
theorem pair_certificate [Fintype A] [Nonempty A] (P : X → S → ℝ)
    (D : Y → S → ℝ) (cert : ∀ i j : Y, i ≠ j → CanSimulate P (collapse (joinRows i j) D))
    (small : Fintype.card A < Fintype.card Y) (U : A → S → ℝ) (d : Y → A) :
    ∃ g : X → A, payoff D U d ≤ payoff P U g :=
  have collision : ¬ Function.Injective d :=
    fun h => (not_le_of_gt small) (Fintype.card_le_of_injective d h)
  let ⟨i, j, same, ne⟩ := Function.not_injective_iff.mp collision
  have fixed (z : Y) : d (joinRows i j z) = d z :=
    if hz : z = j then
      (congrArg d (show joinRows i j z = i from ite_eq_left hz)).trans
        (same.trans (congrArg d hz.symm))
    else congrArg d (show joinRows i j z = z from ite_eq_right hz)
  let ⟨g,hg⟩ := simulation_payoff P _ U d (cert i j ne)
  ⟨g, (collapsed_payoff D U d _ fixed).symm.le.trans hg⟩

omit [DecidableEq Y] in
/-- Relabel one chosen action per rival signal. This is the signal-count
    upper bound, expressed as transport of a strict payoff separation. -/
theorem restrict_menu (P : X → S → ℝ) (D : Y → S → ℝ) (U : A → S → ℝ)
    (d : Y → A) (lose : ∀ g : X → A, payoff P U g < payoff D U d) :
    ∃ V : Y → S → ℝ, ∀ h : X → Y, payoff P V h < payoff D V id :=
  ⟨fun y => U (d y), fun h => lose (fun x => d (h x))⟩

end F06.Blackwell
#print axioms F06.Blackwell.pair_certificate
#print axioms F06.Blackwell.restrict_menu


#print axioms F06.Blackwell.collapsed_payoff

#print axioms F06.Blackwell.simulation_payoff
