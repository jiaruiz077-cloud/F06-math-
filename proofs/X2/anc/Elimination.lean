import Scalar
import Mathlib.Algebra.CharP.Subring
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Lemma 3.1. A common prime-field scalar from power compatibility

For a commuting pair we homogenize the prime-field polynomial identity
before evaluating. The ambient ring need not be commutative or reduced.
The final step uses the annihilator argument of `Scalar`.
-/

namespace F06.P44

section PolynomialIdentity

open Polynomial

/-- Enumerate the roots by exactly the representatives used in `factors`. -/
theorem prime_field_factorization (p : ℕ) (hp : p.Prime) :
    (∏ u ∈ Finset.range p, (X - C (u : ZMod p))) = X ^ p - X := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hm : (X ^ p - X : (ZMod p)[X]).Monic := by
    apply monic_X_pow_sub
    rw [degree_X]
    exact_mod_cast hp.one_lt
  have h := (splits_X_pow_char_sub_X (ZMod p) p).eq_prod_roots_of_monic hm
  have hr := FiniteField.roots_X_pow_card_sub_X (ZMod p)
  rw [ZMod.card] at hr
  rw [hr] at h
  change X ^ p - X = ∏ u : ZMod p, (X - C u) at h
  refine Eq.trans ?_ h.symm
  exact Finset.prod_nbij' (fun u : ℕ => (u : ZMod p)) ZMod.val
    (fun _ _ => Finset.mem_univ _) (fun u _ => Finset.mem_range.mpr u.val_lt)
    (fun _ hu => ZMod.val_natCast_of_lt (Finset.mem_range.mp hu))
    (fun u _ => ZMod.natCast_zmod_val u) (fun _ _ => rfl)

/-- Homogenization, including the zero root. No division by the second variable. -/
theorem homogeneous_factorization (p : ℕ) (hp : p.Prime) :
    (∏ u ∈ Finset.range p, (MvPolynomial.X (0 : Fin 2) -
      MvPolynomial.C (u : ZMod p) * MvPolynomial.X 1)) =
      MvPolynomial.X 0 ^ p - MvPolynomial.X 0 * MvPolynomial.X 1 ^ (p - 1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h := homogenize_finsetProd (s := Finset.range p)
    (p := fun u => X - C (u : ZMod p)) (n := fun _ => 1)
    (fun _ _ => (natDegree_X_sub_C _).le)
  rw [prime_field_factorization p hp] at h
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h
  simpa only [homogenize_sub, homogenize_X_pow (le_refl p), homogenize_X hp.ne_zero,
    homogenize_X one_ne_zero, homogenize_C, Nat.sub_self, pow_zero, pow_one, mul_one]
    using h.symm

/-- Evaluation in an arbitrary commutative ring of characteristic `p`. -/
private theorem ordered_product_comm {A : Type*} [CommRing A] (p : ℕ) (hp : p.Prime)
    [CharP A p] (x y : A) :
    ((List.range p).map (fun u : ℕ => x - (u : A) * y)).prod =
      x ^ p - x * y ^ (p - 1) := by
  let ev := MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl p) A) ![x, y]
  have h := congrArg ev (homogeneous_factorization p hp)
  simp only [ev, map_prod, map_sub, map_mul, map_pow, MvPolynomial.eval₂Hom_X',
    map_natCast] at h
  exact h

end PolynomialIdentity

variable {R : Type*} [Ring R] {D : TwoSidedIdeal R} {f : R → R}

open scoped IsMulCommutative in
/-- Only the two given elements must commute. The product in `R` is ordered. -/
theorem ordered_product_of_commute (p : ℕ) (hp : p.Prime) [CharP R p]
    {x y : R} (hxy : Commute x y) :
    ((List.range p).map (fun u : ℕ => x - (u : R) * y)).prod =
      x ^ p - x * y ^ (p - 1) := by
  let A := Subring.closure ({x, y} : Set R)
  let _ : IsMulCommutative A := Subring.isMulCommutative_closure
    (Set.pairwise_pair.mpr (fun _ => ⟨hxy, hxy.symm⟩))
  let a : A := ⟨x, Subring.subset_closure (by simp)⟩
  let b : A := ⟨y, Subring.subset_closure (by simp)⟩
  have h := congrArg A.subtype (ordered_product_comm p hp a b)
  simp only [map_list_prod, List.map_map, Function.comp_def, map_sub, map_mul,
    map_pow, map_natCast] at h
  exact h

/-- Both expressions for the image of `d * d` have the same argument. -/
lemma Bilateral.commute (h : Bilateral D f) (d : R) (hd : d ∈ D) :
    Commute (f d) d :=
  (h.2 d hd d).symm.trans (h.1 d hd d)

/-- The missing product identity is a conclusion, not a hypothesis. -/
theorem factors_vanish (p : ℕ) (hp : p.Prime) [CharP R p] (h : Bilateral D f)
    (d : R) (hd : d ∈ D) (hpow : f (d ^ p) = f d ^ p) :
    factors f d (List.range p) = 0 := by
  have hright : f (d ^ p) = f d * d ^ (p - 1) := by
    have hdsp : d ^ p = d * d ^ (p - 1) := by
      simpa only [Nat.sub_add_cancel hp.one_lt.le] using pow_succ' d (p - 1)
    rw [hdsp, h.2 d hd]
  exact (ordered_product_of_commute p hp (h.commute d hd)).trans
    (sub_eq_zero.mpr (hpow.symm.trans hright))

/-- One scalar works on the entire ideal. Only the restriction of `f` to `D` matters. -/
theorem scalar_of_frobenius [IsNoetherian Rᵐᵒᵖ R] (p : ℕ) (hp : p.Prime)
    [CharP R p] (hR : PrimeTest R) (hD : ∃ d ∈ D, d ≠ (0 : R)) (h : Bilateral D f)
    (hpow : ∀ d ∈ D, f (d ^ p) = f d ^ p) :
    ∃ u < p, ∀ d ∈ D, f d = (u : R) * d :=
  scalar_on_ideal hR hD h p (fun d hd => factors_vanish p hp h d hd (hpow d hd))

/-- Positive powers stay in the two-sided ideal. -/
lemma power_mem {p : ℕ} (hp : 0 < p) {d : R} (hd : d ∈ D) : d ^ p ∈ D := by
  have hdsp : d ^ p = d * d ^ (p - 1) := by
    simpa only [Nat.sub_add_cancel hp] using pow_succ' d (p - 1)
  rw [hdsp]
  exact D.mul_mem_right _ _ hd

/-- The domain of the map is literally the ideal. No additivity is required. -/
theorem scalar_on_domain [IsNoetherian Rᵐᵒᵖ R] (p : ℕ) (hp : p.Prime)
    [CharP R p] (hR : PrimeTest R) (hD : ∃ d ∈ D, d ≠ (0 : R)) (g : D → R)
    (hl : ∀ (d : D) (a : R), g ⟨a * d.val, D.mul_mem_left _ _ d.property⟩ = a * g d)
    (hr : ∀ (d : D) (b : R), g ⟨d.val * b, D.mul_mem_right _ _ d.property⟩ = g d * b)
    (hpow : ∀ d : D, g ⟨d.val ^ p, power_mem hp.pos d.property⟩ = g d ^ p) :
    ∃ u < p, ∀ d : D, g d = (u : R) * d.val := by
  classical
  let F : R → R := fun d => if hd : d ∈ D then g ⟨d, hd⟩ else 0
  have he (d : R) (hd : d ∈ D) : F d = g ⟨d, hd⟩ := dite_eq_left hd
  have hb : Bilateral D F := by
    constructor
    · intro d hd a
      rw [he _ (D.mul_mem_left a d hd), he d hd]
      exact hl ⟨d, hd⟩ a
    · intro d hd b
      rw [he _ (D.mul_mem_right d b hd), he d hd]
      exact hr ⟨d, hd⟩ b
  have hf (d : R) (hd : d ∈ D) : F (d ^ p) = F d ^ p := by
    rw [he _ (power_mem hp.pos hd), he d hd]
    exact hpow ⟨d, hd⟩
  obtain ⟨u, hu, heq⟩ := scalar_of_frobenius p hp hR hD hb hf
  exact ⟨u, hu, fun d => (he _ d.property).symm.trans (heq _ d.property)⟩

/-- In characteristic two the same choice, zero or identity, works for every input. -/
theorem scalar_in_char_two [IsNoetherian Rᵐᵒᵖ R] [CharP R 2] (hR : PrimeTest R)
    (hD : ∃ d ∈ D, d ≠ (0 : R)) (h : Bilateral D f)
    (hpow : ∀ d ∈ D, f (d ^ 2) = f d ^ 2) :
    (∀ d ∈ D, f d = 0) ∨ (∀ d ∈ D, f d = d) := by
  obtain ⟨u, hu, heq⟩ := scalar_of_frobenius 2 Nat.prime_two hR hD h hpow
  have hu' : u = 0 ∨ u = 1 := by omega
  rcases hu' with rfl | rfl
  · left
    simpa using heq
  · right
    simpa using heq

#print axioms prime_field_factorization
#print axioms homogeneous_factorization
#print axioms ordered_product_of_commute
#print axioms factors_vanish
#print axioms scalar_of_frobenius
#print axioms scalar_on_domain
#print axioms scalar_in_char_two

end F06.P44
