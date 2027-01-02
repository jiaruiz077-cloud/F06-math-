import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
namespace Frame

theorem index_cost (e b nullity d c : ℕ)
    (hr : b ≤ (b+d-e)+nullity)
    (he : e ≤ b+d)
    (h : nullity+d ≤ c) : e ≤ c := by omega

theorem height (x summed error angle sat budget : ℝ)
    (hx : x = summed + error - angle - sat)
    (he : 0 ≤ error) (ha : 0 ≤ angle) (hs : 0 ≤ sat)
    (hb : error+angle+sat ≤ budget) :
    summed-budget ≤ x ∧ x ≤ summed+budget := by
  constructor <;> linarith

theorem projection {V : Type} [AddCommGroup V]
    (u w y : V) (h : y = u - w) : w + y = u := by
  rw [h,add_comm,sub_add_cancel]

end Frame
#print axioms Frame.index_cost
#print axioms Frame.height
#print axioms Frame.projection
