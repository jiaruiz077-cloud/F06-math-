import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Order.WellFounded
import Mathlib.RingTheory.TwoSidedIdeal.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Nat.Cast.Commute

/- Scalar elimination, Lemma 3.1. A map only matters on D.
   No domain, localization, or regular-element assumption. -/
namespace F06.P44
variable {R : Type*} [Ring R] {D : TwoSidedIdeal R} {f : R → R}

def PrimeTest (R : Type*) [Ring R] : Prop :=
  ∀ x y : R, (∀ r : R, x * r * y = 0) → x = 0 ∨ y = 0

def Bilateral (D : TwoSidedIdeal R) (f : R → R) : Prop :=
  (∀ x ∈ D, ∀ a, f (a * x) = a * f x) ∧
  (∀ x ∈ D, ∀ b, f (x * b) = f x * b)

def shift (f : R → R) (u : ℕ) (x : R) : R := f x - u * x

lemma bilateral_shift (h : Bilateral D f) (u : ℕ) : Bilateral D (shift f u) :=
  ⟨fun x hx a => calc
      shift f u (a * x) = a * f x - (u : R) * (a * x) :=
        congrArg (fun z => z - (u : R) * (a * x)) (h.1 x hx a)
      _ = a * f x - a * ((u : R) * x) :=
        congrArg (a * f x - ·) ((mul_assoc _ _ _).symm.trans
          ((congrArg (· * x) (Nat.cast_commute u a).eq).trans (mul_assoc _ _ _)))
      _ = a * shift f u x := (mul_sub _ _ _).symm,
   fun x hx b => calc
      shift f u (x * b) = f x * b - (u : R) * (x * b) :=
        congrArg (fun z => z - (u : R) * (x * b)) (h.2 x hx b)
      _ = f x * b - (u : R) * x * b :=
        congrArg (f x * b - ·) (mul_assoc _ _ _).symm
      _ = shift f u x * b := (sub_mul _ _ _).symm⟩

lemma zero_transfer (hp : PrimeTest R) (h : Bilateral D f)
    (hne : ¬ ∀ y ∈ D, f y = 0) (x : R) (hx : x ∈ D) (hx0 : f x = 0) : x = 0 :=
  Classical.byContradiction fun hxx => hne fun y hy =>
    (hp x (f y) (fun r => calc
      x * r * f y = f (x * r * y) := (h.1 y hy _).symm
      _ = f (x * r) * y := h.2 _ (D.mul_mem_right x r hx) y
      _ = f x * r * y := congrArg (· * y) (h.2 x hx r)
      _ = 0 := (congrArg (fun z => z * r * y) hx0).trans
        ((congrArg (· * y) (zero_mul r)).trans (zero_mul y)))).resolve_left hxx

def factors (f : R → R) (d : R) (l : List ℕ) : R := (l.map (fun u => shift f u d)).prod

lemma erase_factors (hp : PrimeTest R) (h : Bilateral D f) (d : R) (hd : d ∈ D) :
    ∀ (l : List ℕ) (a : R), (∀ u ∈ l, ¬ ∀ x ∈ D, shift f u x = 0) →
    a * factors f d l = 0 → a * d ^ l.length = 0
  | [], a, _, hz => (congrArg (a * ·) (pow_zero d)).trans hz
  | u :: l, a, hn, hz =>
    let b := factors f d l
    let g := shift f u
    let hg := bilateral_shift h u
    let hz' : g (a * d * b) = 0 := calc
      g (a * d * b) = g (a * d) * b := hg.2 _ (D.mul_mem_left a d hd) b
      _ = a * g d * b := congrArg (· * b) (hg.1 d hd a)
      _ = a * (g d * b) := mul_assoc _ _ _
      _ = 0 := hz
    let ht := zero_transfer hp hg (hn u List.mem_cons_self) _
      (D.mul_mem_right _ b (D.mul_mem_left a d hd)) hz'
    let hi := erase_factors hp h d hd l (a * d)
      (fun v hv => hn v (List.mem_cons_of_mem u hv)) ht
    (congrArg (a * ·) (pow_succ' d l.length)).trans
      ((mul_assoc a d _).symm.trans hi)

/-- The product identity at ONE d suffices for equality on the WHOLE ideal.
No regularity of d is needed. The list may repeat scalars. -/
theorem scalar_from_one_product (hp : PrimeTest R) (h : Bilateral D f)
    (l : List ℕ) (d : R) (hd : d ∈ D) (hne : d ^ l.length ≠ 0)
    (hz : factors f d l = 0) : ∃ u ∈ l, ∀ x ∈ D, f x = (u : R) * x :=
  Classical.byContradiction fun hn =>
    hne ((one_mul _).symm.trans (erase_factors hp h d hd l 1
      (fun u hu hh => hn ⟨u, hu, fun x hx => sub_eq_zero.mp (hh x hx)⟩)
      ((one_mul _).trans hz)))

def rightAnn (x : R) : Submodule Rᵐᵒᵖ R where
  carrier := {z | x * z = 0}
  add_mem' := fun {a b} ha hb => (mul_add x a b).trans ((congrArg₂ (· + ·)
    (show x * a = 0 from ha) (show x * b = 0 from hb)).trans (add_zero _))
  zero_mem' := mul_zero _
  smul_mem' := fun r a ha => (mul_assoc x a r.unop).symm.trans
    ((congrArg (· * r.unop) (show x * a = 0 from ha)).trans (zero_mul _))

lemma powers_ne_zero (x r : R) (hx : x ≠ 0) (hh : rightAnn (x*r*x) ≤ rightAnn x) :
    ∀ n : ℕ, (x*r)^n ≠ 0 :=
  let step : ∀ n : ℕ, (x*r)^n * x ≠ 0 ∧ ∃ t, (x*r)^n * x = x*t :=
    Nat.rec (motive := fun n : ℕ => (x*r)^n * x ≠ 0 ∧ ∃ t, (x*r)^n * x = x*t)
      (let h0 := (congrArg (· * x) (pow_zero (x*r))).trans (one_mul _)
       ⟨fun he => hx (h0.symm.trans he), 1, h0.trans (mul_one x).symm⟩)
      (fun n h => h.2.elim fun t ht =>
        let e : (x*r)^(n+1) * x = x*r*x*t := calc
          _ = (x*r)*(x*r)^n*x := congrArg (· * x) (pow_succ' _ _)
          _ = (x*r)*((x*r)^n*x) := mul_assoc _ _ _
          _ = (x*r)*(x*t) := congrArg ((x*r)*·) ht
          _ = x*r*x*t := (mul_assoc _ _ _).symm
        ⟨fun he => h.1 (ht.trans (hh (show t ∈ rightAnn (x*r*x) from e.symm.trans he))),
         r * (x*t), e.trans ((mul_assoc _ _ _).trans (mul_assoc _ _ _))⟩)
  fun n he => (step n).1 ((congrArg (· * x) he).trans (zero_mul _))

theorem ideal_witness [IsNoetherian Rᵐᵒᵖ R] (hp : PrimeTest R)
    (hD : ∃ x ∈ D, x ≠ (0 : R)) : ∃ d ∈ D, ∀ n : ℕ, d^n ≠ 0 :=
  (exists_maximalFor_of_wellFoundedGT (fun x => x ∈ D ∧ x ≠ 0) rightAnn hD).elim
    fun x hm =>
      let hx := hm.1
      let hrr : ¬ ∀ r, x*r*x = 0 := fun h => hx.2 ((hp x x h).resolve_left hx.2)
      (Classical.not_forall.mp hrr).elim fun r hr =>
        let hd := D.mul_mem_right x r hx.1
        let hle : rightAnn x ≤ rightAnn (x*r*x) :=
          fun {z} hz => (mul_assoc (x*r) x z).trans
            ((congrArg ((x*r)*·) (show x*z=0 from hz)).trans (mul_zero _))
        let hge : rightAnn (x*r*x) ≤ rightAnn x :=
          hm.2 ⟨D.mul_mem_right _ _ hd, hr⟩ hle
        ⟨x*r, hd, powers_ne_zero x r hx.2 hge⟩

/-- Use with p in characteristic p and the factored Frobenius identity.
    The algebraic statement itself does not need a characteristic restriction. -/
theorem scalar_on_ideal [IsNoetherian Rᵐᵒᵖ R] (hp : PrimeTest R)
    (hD : ∃ x ∈ D, x ≠ (0 : R)) (h : Bilateral D f) (p : ℕ)
    (hprod : ∀ x ∈ D, factors f x (List.range p) = 0) :
    ∃ u < p, ∀ x ∈ D, f x = (u : R) * x :=
  (ideal_witness hp hD).elim fun d hd =>
    (scalar_from_one_product hp h _ d hd.1 (hd.2 _) (hprod d hd.1)).elim
      fun u hu => ⟨u, List.mem_range.mp hu.1, hu.2⟩

#print axioms scalar_from_one_product
#print axioms ideal_witness
#print axioms scalar_on_ideal
end F06.P44
