namespace CycleTest

-- Strict loss in a list of nonnegative fixed-point counts.
def ordered : List Nat → List Nat → Prop
  | [], [] => True
  | x :: xs, y :: ys => x ≤ y ∧ ordered xs ys
  | _, _ => False

theorem strict_loss (xs ys : List Nat)
    (h : ordered xs ys) (hne : xs ≠ ys) : xs.sum < ys.sum := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [ordered]
  | cons x as ih =>
    cases ys with
    | nil => exact False.elim h
    | cons y bs =>
      change x ≤ y ∧ ordered as bs at h
      simp only [List.sum_cons]
      by_cases e : as = bs
      · subst bs
        have hxy : x ≠ y := by intro he; subst y; exact hne rfl
        omega
      · have hlt := ih bs h.2 e
        omega

-- In a column of p-power periods, earlier levels never contribute once
-- the minimum period is raised past their index.
def counts (e : Nat) (fixed : Nat → Nat) (j : Nat) : Nat :=
  if e ≤ j then fixed j else 0

theorem loses_level (e f : Nat) (fixed : Nat → Nat) (he : e < f)
    (hp : 0 < fixed e) :
    counts f fixed e < counts e fixed e ∧
    ∀ j, counts f fixed j ≤ counts e fixed j := by
  constructor
  · simp [counts, Nat.not_le_of_gt he, hp]
  · intro j
    unfold counts
    split <;> split <;> omega
end CycleTest
#print axioms CycleTest.strict_loss
#print axioms CycleTest.loses_level
