namespace Layers
def smithTail (es : List Nat) (j : Nat) : Nat :=
  (es.filter (fun e => decide (e ≥ j))).length

def smithMult (es : List Nat) (j : Nat) : Nat :=
  (es.filter (fun e => decide (e = j))).length

def smithLen (N r : Nat) (es : List Nat) (j : Nat) : Nat :=
  j * (N - r) + (es.map (fun e => min j e)).sum

theorem smith_tail_split (es : List Nat) (j : Nat) :
    smithTail es j = smithMult es j + smithTail es (j + 1) := by
  induction es with
  | nil => simp [smithTail, smithMult]
  | cons x xs ih =>
    simp only [smithTail, smithMult, List.filter_cons]
    by_cases h1 : x = j
    · subst h1
      have hge : decide (x ≥ x) = true := by simp
      have hgt : decide (x ≥ x + 1) = false := by simp
      have heq : decide (x = x) = true := by simp
      rw [hge, hgt, heq]
      simp only [smithTail, smithMult, ↓reduceIte, Bool.false_eq_true, List.length_cons] at *
      omega
    · have heq : decide (x = j) = false := by simp [h1]
      rw [heq]
      by_cases h2 : x ≥ j + 1
      · have hge : decide (x ≥ j) = true := by simp [show x ≥ j by omega]
        have hgt : decide (x ≥ j + 1) = true := by simp [h2]
        rw [hge, hgt]
        simp only [smithTail, smithMult, ↓reduceIte, Bool.false_eq_true, List.length_cons] at *
        omega
      · have hge : decide (x ≥ j) = false := by simp [show ¬(x ≥ j) by omega]
        have hgt : decide (x ≥ j + 1) = false := by simp [h2]
        rw [hge, hgt]
        simp only [smithTail, smithMult, Bool.false_eq_true, ↓reduceIte] at *
        omega


theorem layer (b source target loss result : Nat)
    (h1 : source ≤ b) (h2 : loss ≤ b-source)
    (h3 : b+target ≤ result+loss) : source+target ≤ result := by omega
theorem kill_one (xs : List Nat) (a h : Nat) :
    smithTail (a :: xs) h ≤ smithTail xs h + 1 := by
  by_cases k : a ≥ h <;> simp [smithTail, k]

end Layers
#print axioms Layers.smith_tail_split
#print axioms Layers.layer
#print axioms Layers.kill_one
