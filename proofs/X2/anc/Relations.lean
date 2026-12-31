import Elimination
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Notation.Support

/-!
# Proposition 3.2. A prime-field direction in a nonzero bimodule of relations

We require a left submodule of tuples to be stable under common right
multiplication. Only tuples with mutually commuting entries are required
to have their coordinatewise p-th powers in the submodule.
-/

namespace F06.P44

variable {ι R : Type*} [Ring R] {M N : Submodule R (ι → R)}
    {D : TwoSidedIdeal R} {k : ι} {L : R → ι → R}

/-- Together with left submodule structure this is the bimodule condition. -/
def RightStable (M : Submodule R (ι → R)) : Prop :=
  ∀ a ∈ M, ∀ r : R, (fun i => a i * r) ∈ M

/-- The power rule is required only on individual tuples with commuting entries. -/
def CommutingPowerClosed (p : ℕ) (M : Submodule R (ι → R)) : Prop :=
  ∀ a ∈ M, (∀ i j, Commute (a i) (a j)) → (fun i => a i ^ p) ∈ M

/-- Restrict to tuples supported on S, keeping the original indexing. -/
def supported (M : Submodule R (ι → R)) (S : Set ι) : Submodule R (ι → R) where
  carrier := {a | a ∈ M ∧ ∀ i ∉ S, a i = 0}
  zero_mem' := ⟨M.zero_mem, fun _ _ => rfl⟩
  add_mem' := by
    intro a b ha hb
    exact ⟨M.add_mem ha.1 hb.1, fun i hi => by rw [Pi.add_apply, ha.2 i hi, hb.2 i hi, add_zero]⟩
  smul_mem' := by
    intro r a ha
    exact ⟨M.smul_mem r ha.1, fun i hi => by rw [Pi.smul_apply, ha.2 i hi, smul_zero]⟩

lemma supported_le (M : Submodule R (ι → R)) (S : Set ι) : supported M S ≤ M :=
  fun _ ha => ha.1

lemma RightStable.supported_on (hr : RightStable M) (S : Set ι) :
    RightStable (supported M S) := by
  intro a ha r
  exact ⟨hr a ha.1 r, fun i hi => by simp only [ha.2 i hi, zero_mul]⟩

lemma CommutingPowerClosed.supported_on {p : ℕ} (hc : CommutingPowerClosed p M)
    (hp : p ≠ 0) (S : Set ι) : CommutingPowerClosed p (supported M S) := by
  intro a ha hcomm
  exact ⟨hc a ha.1 hcomm, fun i hi => by simp only [ha.2 i hi, zero_pow hp]⟩

/-- Choose a minimal nonempty support. A difference with vanishing k-th
entry would have strictly smaller support unless it were zero. -/
theorem minimal_projection [Finite ι] (hM : M ≠ ⊥) :
    ∃ (S : Set ι) (k : ι), (∃ a ∈ supported M S, a k ≠ 0) ∧
      Set.InjOn (fun a : ι → R => a k) (supported M S : Set (ι → R)) := by
  obtain ⟨a, ha⟩ := exists_minimalFor_of_wellFoundedLT
    (fun a => a ∈ M ∧ a ≠ 0) Function.support (Submodule.exists_mem_ne_zero_of_ne_bot hM)
  obtain ⟨k, hk⟩ := Function.support_nonempty_iff.mpr ha.1.2
  have hmem : a ∈ supported M (Function.support a) :=
    ⟨ha.1.1, Function.support_subset_iff'.mp Set.Subset.rfl⟩
  refine ⟨Function.support a, k, ⟨a, hmem, Function.mem_support.mp hk⟩, ?_⟩
  intro b hb c hc heq
  have hbc : b - c ∈ supported M (Function.support a) :=
    (supported M _).sub_mem hb hc
  by_contra hne
  have hsub : Function.support (b - c) ⊆ Function.support a :=
    Function.support_subset_iff'.mpr hbc.2
  have hback := ha.2 ⟨hbc.1, sub_ne_zero.mpr hne⟩ hsub
  exact Function.mem_support.mp (hback hk) (sub_eq_zero.mpr heq)

/-- The image of a coordinate projection is a genuine two-sided ideal. -/
def coordinateIdeal (hr : RightStable N) (k : ι) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {d | ∃ a ∈ N, a k = d}
    ⟨0, N.zero_mem, rfl⟩
    (by
      rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨a + b, N.add_mem ha hb, rfl⟩)
    (by
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨-a, N.neg_mem ha, rfl⟩)
    (by
      rintro r _ ⟨a, ha, rfl⟩
      exact ⟨r • a, N.smul_mem r ha, rfl⟩)
    (by
      rintro _ r ⟨a, ha, rfl⟩
      exact ⟨_, hr a ha r, rfl⟩)

lemma mem_coordinateIdeal (hr : RightStable N) (k : ι) (d : R) :
    d ∈ coordinateIdeal hr k ↔ ∃ a ∈ N, a k = d := by
  simp only [coordinateIdeal, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]

/-- Invert the injective projection on its image. We record additivity
as well as the two multiplicative identities used below. -/
theorem projection_lift (hr : RightStable N)
    (hinj : Set.InjOn (fun a : ι → R => a k) (N : Set (ι → R))) :
    ∃ L : R → ι → R, (∀ d ∈ coordinateIdeal hr k, L d ∈ N ∧ L d k = d) ∧
      (∀ d ∈ coordinateIdeal hr k, ∀ e ∈ coordinateIdeal hr k, L (d + e) = L d + L e) ∧
      (∀ i, Bilateral (coordinateIdeal hr k) (fun d => L d i)) := by
  let D := coordinateIdeal hr k
  have hex (d : R) : ∃ a : ι → R, d ∈ D → a ∈ N ∧ a k = d := by
    by_cases hd : d ∈ D
    · obtain ⟨a, ha⟩ := (mem_coordinateIdeal hr k d).mp hd
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => (hd h).elim⟩
  choose L hL using hex
  have unique (d : R) (hd : d ∈ D) (a : ι → R) (ha : a ∈ N) (he : a k = d) :
      L d = a := hinj (hL d hd).1 ha ((hL d hd).2.trans he.symm)
  refine ⟨L, hL, ?_, ?_⟩
  · intro d hd e he
    apply unique _ (D.add_mem hd he) _ (N.add_mem (hL d hd).1 (hL e he).1)
    rw [Pi.add_apply, (hL d hd).2, (hL e he).2]
  · intro i
    constructor
    · intro d hd r
      have hmul := unique _ (D.mul_mem_left r d hd) _ (N.smul_mem r (hL d hd).1)
        (congrArg (r * ·) (hL d hd).2)
      exact congrFun hmul i
    · intro d hd r
      have hmul := unique _ (D.mul_mem_right d r hd) _ (hr _ (hL d hd).1 r)
        (congrArg (· * r) (hL d hd).2)
      exact congrFun hmul i

/-- Commutation is derived for all coordinates at the same argument. -/
lemma Bilateral.commute_images {f g : R → R} (hf : Bilateral D f) (hg : Bilateral D g)
    (d : R) (hd : d ∈ D) : Commute (f d) (g d) := by
  calc
    f d * g d = f (d * g d) := (hf.2 d hd _).symm
    _ = f (g d * d) := congrArg f (hg.commute d hd).symm.eq
    _ = g d * f d := hf.1 d hd _

/-- The restricted power rule and uniqueness force the lift to preserve powers. -/
theorem lift_preserves_powers {p : ℕ} (hp : 0 < p) (hc : CommutingPowerClosed p N)
    (hinj : Set.InjOn (fun a : ι → R => a k) (N : Set (ι → R)))
    (hL : ∀ d ∈ D, L d ∈ N ∧ L d k = d)
    (hb : ∀ i, Bilateral D (fun d => L d i)) (d : R) (hd : d ∈ D) :
    L (d ^ p) = fun i => L d i ^ p := by
  have hcomm (i j : ι) : Commute (L d i) (L d j) :=
    (hb i).commute_images (hb j) d hd
  have ht := hL _ (power_mem hp hd)
  exact hinj ht.1 (hc _ (hL d hd).1 hcomm)
    (ht.2.trans (congrArg (· ^ p) (hL d hd).2).symm)

/-- Main result for relations. A nonzero relation bimodule satisfying the
restricted power rule contains a whole ideal in one prime-field direction.
The direction is normalized at a distinguished coordinate. -/
theorem exists_prime_direction [Finite ι] [IsNoetherian Rᵐᵒᵖ R]
    (p : ℕ) (hp : p.Prime) [CharP R p] (hR : PrimeTest R)
    (hM : M ≠ ⊥) (hr : RightStable M) (hc : CommutingPowerClosed p M) :
    ∃ (u : ι → ZMod p) (D : TwoSidedIdeal R), u ≠ 0 ∧ (∃ k, u k = 1) ∧
      (∃ d ∈ D, d ≠ (0 : R)) ∧
      ∀ d ∈ D, (fun i => ZMod.castHom (dvd_refl p) R (u i) * d) ∈ M := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨S, k, ⟨a, ha, hak⟩, hinj⟩ := minimal_projection hM
  have hr' := hr.supported_on S
  have hc' := hc.supported_on hp.ne_zero S
  let D := coordinateIdeal hr' k
  have hD : ∃ d ∈ D, d ≠ (0 : R) :=
    ⟨a k, (mem_coordinateIdeal hr' k _).mpr ⟨a, ha, rfl⟩, hak⟩
  obtain ⟨L, hL, _, hb⟩ := projection_lift hr' hinj
  have hpow := lift_preserves_powers hp.pos hc' hinj hL hb
  let cast := ZMod.castHom (dvd_refl p) R
  have hcoeff (i : ι) : ∃ c : ZMod p, (i = k → c = 1) ∧
      ∀ d ∈ D, L d i = cast c * d := by
    by_cases hi : i = k
    · subst i
      exact ⟨1, fun _ => rfl, fun d hd => by rw [map_one, one_mul, (hL d hd).2]⟩
    · obtain ⟨n, _, hn⟩ := scalar_of_frobenius p hp hR hD (hb i)
        (fun d hd => congrFun (hpow d hd) i)
      exact ⟨(n : ZMod p), fun he => (hi he).elim, fun d hd => by
        rw [map_natCast]
        exact hn d hd⟩
  choose u hu huL using hcoeff
  have huk : u k = 1 := hu k rfl
  have hu0 : u ≠ 0 := fun hz => one_ne_zero (huk.symm.trans (congrFun hz k))
  refine ⟨u, D, hu0, ⟨k, huk⟩, hD, ?_⟩
  intro d hd
  have he : L d = fun i => cast (u i) * d := funext fun i => huL i d hd
  exact he ▸ supported_le M S (hL d hd).1

#print axioms minimal_projection
#print axioms projection_lift
#print axioms lift_preserves_powers
#print axioms exists_prime_direction

end F06.P44
