namespace Denominators

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

theorem fact_eq_mul_pred {n : Nat} (hn : 0 < n) : fact n = n * fact (n - 1) := by
  cases n with
  | zero => omega
  | succ k => rfl

def v2 (n : Nat) : Nat :=
  if h : 0 < n ∧ n % 2 = 0 then 1 + v2 (n / 2) else 0
termination_by n
decreasing_by
  omega

theorem v2_zero : v2 0 = 0 := by
  unfold v2; simp

theorem v2_one : v2 1 = 0 := by
  unfold v2; simp

theorem v2_of_odd {n : Nat} (h : n % 2 = 1) : v2 n = 0 := by
  unfold v2
  have : ¬ (0 < n ∧ n % 2 = 0) := by omega
  simp [this]

theorem v2_two_mul {n : Nat} (hn : 0 < n) : v2 (2 * n) = 1 + v2 n := by
  conv => lhs; unfold v2
  have hcond : 0 < 2 * n ∧ (2 * n) % 2 = 0 := by omega
  simp [hcond]

theorem v2_pow_two : ∀ k : Nat, v2 (2 ^ k) = k
  | 0 => v2_one
  | k + 1 => by
    rw [Nat.pow_succ, Nat.mul_comm, v2_two_mul (Nat.pow_pos (by omega)), v2_pow_two k]
    omega

theorem v2_mul : ∀ {a b : Nat}, 0 < a → 0 < b → v2 (a * b) = v2 a + v2 b := by
  intro a
  refine Nat.strongRecOn (motive := fun a => ∀ {b : Nat}, 0 < a → 0 < b → v2 (a * b) = v2 a + v2 b) a ?_
  intro a ih b ha hb
  by_cases ha2 : a % 2 = 0
  · have ha' : a = 2 * (a / 2) := by omega
    have hpos : 0 < a / 2 := by omega
    have hlt : a / 2 < a := by omega
    rw [ha', Nat.mul_assoc, v2_two_mul (Nat.mul_pos hpos hb), v2_two_mul hpos, ih (a / 2) hlt hpos hb]
    omega
  · have ha1 : a % 2 = 1 := by omega
    rw [v2_of_odd ha1, Nat.zero_add]
    refine Nat.strongRecOn (motive := fun b => 0 < b → v2 (a * b) = v2 b) b ?_ hb
    intro b ihb hb
    by_cases hb2 : b % 2 = 0
    · have hb' : b = 2 * (b / 2) := by omega
      have hbpos : 0 < b / 2 := by omega
      have hblt : b / 2 < b := by omega
      rw [hb', ← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc,
          v2_two_mul (Nat.mul_pos ha hbpos), v2_two_mul hbpos, ihb (b / 2) hblt hbpos]
    · have hb1 : b % 2 = 1 := by omega
      have hab1 : (a * b) % 2 = 1 := by
        rw [Nat.mul_mod, ha1, hb1]
      rw [v2_of_odd hb1, v2_of_odd hab1]

theorem pow_two_v2_dvd : ∀ n : Nat, 2 ^ v2 n ∣ n := by
  intro n
  refine Nat.strongRecOn (motive := fun n => 2 ^ v2 n ∣ n) n ?_
  intro n ih
  by_cases hcond : 0 < n ∧ n % 2 = 0
  · have hn' : n = 2 * (n / 2) := by omega
    have hpos : 0 < n / 2 := by omega
    have hlt : n / 2 < n := by omega
    rw [hn', v2_two_mul hpos, Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_dvd_mul_left 2 (ih (n / 2) hlt)
  · have hv : v2 n = 0 := by unfold v2; simp [hcond]
    rw [hv, Nat.pow_zero]
    exact Nat.one_dvd n

theorem not_pow_two_succ_v2_dvd {n : Nat} (hn : 0 < n) : ¬ (2 ^ (v2 n + 1) ∣ n) := by
  refine Nat.strongRecOn (motive := fun n => 0 < n → ¬ (2 ^ (v2 n + 1) ∣ n)) n ?_ hn
  intro n ih hn
  by_cases h2 : n % 2 = 0
  · have hn' : n = 2 * (n / 2) := by omega
    have hpos : 0 < n / 2 := by omega
    have hlt : n / 2 < n := by omega
    rw [hn', v2_two_mul hpos]
    have hexp : 1 + v2 (n / 2) + 1 = (v2 (n / 2) + 1) + 1 := by omega
    rw [hexp, Nat.pow_succ, Nat.mul_comm]
    intro hdvd
    have hdvd' : 2 ^ (v2 (n / 2) + 1) ∣ n / 2 :=
      Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2) hdvd
    exact ih (n / 2) hlt hpos hdvd'
  · have h1 : n % 2 = 1 := by omega
    rw [v2_of_odd h1, Nat.zero_add, Nat.pow_one]
    intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    omega

theorem pow_two_dvd_iff_le_v2 {n k : Nat} (hn : 0 < n) : 2 ^ k ∣ n ↔ k ≤ v2 n := by
  constructor
  · intro hdvd
    by_cases hle : k ≤ v2 n
    · exact hle
    · exfalso
      have hlt : v2 n + 1 ≤ k := by omega
      have hpow : 2 ^ (v2 n + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 hlt
      exact not_pow_two_succ_v2_dvd hn (Nat.dvd_trans hpow hdvd)
  · intro hle
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 hle) (pow_two_v2_dvd n)

theorem v2_fact_double : ∀ m : Nat, v2 (fact (2 * m)) = m + v2 (fact m)
  | 0 => by simp [fact, v2_one]
  | m + 1 => by
    have hstep : fact (2 * (m + 1)) = 2 * (m + 1) * ((2 * m + 1) * fact (2 * m)) := by
      have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      conv => lhs; rw [h1, fact, fact]
      have h2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [h2]
    rw [hstep]
    have hpos1 : 0 < 2 * (m + 1) := by omega
    have hpos2 : 0 < (2 * m + 1) * fact (2 * m) := Nat.mul_pos (by omega) (fact_pos (2 * m))
    rw [v2_mul hpos1 hpos2, v2_two_mul (Nat.succ_pos m),
        v2_mul (by omega : 0 < 2 * m + 1) (fact_pos (2 * m)),
        v2_of_odd (by omega : (2 * m + 1) % 2 = 1),
        v2_fact_double m]
    have hf : fact (m + 1) = (m + 1) * fact m := rfl
    rw [hf, v2_mul (Nat.succ_pos m) (fact_pos m)]
    omega

def T1 (n : Nat) : Nat := 2 ^ (n - 2) * fact (n - 1)

def Dminus (n : Nat) : Nat := 2 ^ (n - 1) * fact (n - 1)

def bExp (n : Nat) : Nat := (n - 1) + v2 (fact n)

def sExp (n : Nat) : Nat := v2 n

def a2Exp (n : Nat) : Nat := n + v2 (fact n)

theorem v2_T1_and_block_exponents {n : Nat} (hn : 2 ≤ n) :
    v2 (T1 n) = bExp n - sExp n - 1 ∧
    v2 (2 * n * T1 n) = bExp n ∧
    v2 (2 * T1 n) = bExp n - sExp n ∧
    v2 (Dminus n) = bExp n - sExp n := by
  have hnpos : 0 < n := by omega
  have hfact : v2 (fact n) = v2 n + v2 (fact (n - 1)) := by
    rw [fact_eq_mul_pred hnpos, v2_mul hnpos (fact_pos (n - 1))]
  have hT1pos : 0 < T1 n := Nat.mul_pos (Nat.pow_pos (by omega)) (fact_pos (n - 1))
  have hT1 : v2 (T1 n) = (n - 2) + v2 (fact (n - 1)) := by
    unfold T1
    rw [v2_mul (Nat.pow_pos (by omega)) (fact_pos (n - 1)), v2_pow_two]
  have hD : v2 (Dminus n) = (n - 1) + v2 (fact (n - 1)) := by
    unfold Dminus
    rw [v2_mul (Nat.pow_pos (by omega)) (fact_pos (n - 1)), v2_pow_two]
  have h2T1 : v2 (2 * T1 n) = 1 + v2 (T1 n) := v2_two_mul hT1pos
  have h2nT1 : v2 (2 * n * T1 n) = 1 + v2 n + v2 (T1 n) := by
    rw [Nat.mul_assoc, v2_two_mul (Nat.mul_pos hnpos hT1pos), v2_mul hnpos hT1pos]
    omega
  unfold bExp sExp
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem wreath_Q8_order_exact (m : Nat) :
    3 * m + v2 (fact m) = a2Exp (2 * m) := by
  unfold a2Exp
  rw [v2_fact_double m]
  omega

theorem odd_denom_span_ne_half {num q : Int} (hq : q % 2 = 1 ∨ q % 2 = -1) :
    2 * num ≠ q := by
  omega

theorem sl2_center_rational_counterexample (k2 k4 k6 : Int) :
    2 * (3 * k2 + 3 * k4 + k6) ≠ 3 := by
  omega
end Denominators
#print axioms Denominators.fact_pos
#print axioms Denominators.fact_eq_mul_pred
#print axioms Denominators.v2_zero
#print axioms Denominators.v2_one
#print axioms Denominators.v2_of_odd
#print axioms Denominators.v2_two_mul
#print axioms Denominators.v2_pow_two
#print axioms Denominators.v2_mul
#print axioms Denominators.pow_two_v2_dvd
#print axioms Denominators.not_pow_two_succ_v2_dvd
#print axioms Denominators.pow_two_dvd_iff_le_v2
#print axioms Denominators.v2_fact_double
#print axioms Denominators.v2_T1_and_block_exponents
#print axioms Denominators.wreath_Q8_order_exact
#print axioms Denominators.odd_denom_span_ne_half
#print axioms Denominators.sl2_center_rational_counterexample
