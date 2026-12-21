import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-! # F.1. Order selection in experiment 17

The gain g is in nats, with a₂ and a₃ the absolute lag correlations.
This is a specification of the deterministic gate on its inputs. It
implies no improvement of logical risk or accuracy of the estimators.
-/
namespace RenewalQEC.Methods.Scores
noncomputable section

def order (g a₂ a₃ : ℝ) (T : ℕ) : ℕ :=
  if 1000 * g > 1.5 then
    if a₃ ≥ 0.70 * a₂ ∧ a₃ ≥ 0.05 ∧ T ≥ 4 then 3 else 2
  else 1

theorem order_spec (g a₂ a₃ : ℝ) (T : ℕ) :
    let k := order g a₂ a₃ T
    let gate := a₃ ≥ 0.70 * a₂ ∧ a₃ ≥ 0.05 ∧ T ≥ 4
    (k = 1 ↔ 1000 * g ≤ 1.5) ∧
    (k = 3 ↔ 1000 * g > 1.5 ∧ gate) ∧
    (k = 2 ↔ 1000 * g > 1.5 ∧ ¬ gate) := by
  by_cases h : 1000 * g > 1.5
  · by_cases h' : a₃ ≥ 0.70 * a₂ ∧ a₃ ≥ 0.05 ∧ T ≥ 4
    · simp [order, h, h', not_le.mpr h]
    · simp [order, h, h', not_le.mpr h]
  · simp [order, h, le_of_not_gt h]

end
end RenewalQEC.Methods.Scores
