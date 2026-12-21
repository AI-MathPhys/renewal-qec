import Mathlib.Algebra.BigOperators.Field
import RenewalQEC.MethodsAcquisition

/-! # C.4. Exact value of prospective calibration

Bayesian updating preserves the prior in expectation, including when
some observations have zero predictive mass. Apply the row regret
identity a second time to the posterior mean tables. This gives a
necessary and sufficient condition for a proposed experiment to have
strictly positive decision value.
-/
namespace RenewalQEC.Methods
noncomputable section
namespace Acquisition

variable {Θ Y Z L : Type} [Fintype Θ] [Fintype Z] [Fintype L] [Nonempty L]

variable (π : Θ → ℝ) (P : Θ → Z → ℝ) (hp : ∀ i, 0 ≤ π i)
  (hP : ∀ i z, 0 ≤ P i z) (hn : ∀ i, ∑ z, P i z = 1)

include hp hP in
omit [Fintype Z] in
theorem evidence_nn (z : Z) : 0 ≤ evidence π P z :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hP i z)

include hp hP in
omit [Fintype Z] in
theorem posterior_valid (z : Z) (h : 0 < evidence π P z) :
    (∀ i, 0 ≤ posterior π P z i) ∧ ∑ i, posterior π P z i = 1 := by
  refine ⟨fun i => div_nonneg (mul_nonneg (hp i) (hP i z)) h.le,?_⟩
  rw [show (∑ i, posterior π P z i) = evidence π P z / evidence π P z by
    simp only [posterior,evidence,Finset.sum_div]]
  exact div_self h.ne'

include hp hP hn in
theorem prior_mean (i : Θ) : ∑ z, evidence π P z * posterior π P z i = π i := by
  have he (z) : evidence π P z * posterior π P z i = π i * P i z := by
    by_cases h : evidence π P z = 0
    · rw [h,zero_mul]
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hp j) (hP j z))
        |>.mp h i (Finset.mem_univ i)).symm
    · rw [posterior,mul_div_cancel₀ _ h]
  simp_rw [he,← Finset.mul_sum,hn,mul_one]

include hp hP hn in
theorem average_back (f : Θ → ℝ) :
    ∑ z, evidence π P z * (∑ i, posterior π P z i * f i) = ∑ i, π i * f i := by
  simp only [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,prior_mean π P hp hP hn]

variable [Fintype Y] (W : Θ → Y → L → ℝ)
def after (z : Z) := meanMass (posterior π P z) W
def gain := regret π W - ∑ z, evidence π P z * regret (posterior π P z) W

include hp hP hn in
theorem gain_identity : gain π P W = regret (evidence π P) (after π P W) := by
  have he : meanMass (evidence π P) (after π P W) = meanMass π W := by
    funext y l
    exact average_back π P hp hP hn (fun i => W i y l)
  unfold gain regret
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Z)),← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold row
  simp only [he,mul_sub,Finset.sum_sub_distrib]
  rw [average_back π P hp hP hn (fun i => maxClassMass (W i) y)]
  unfold after
  ring

include hp hP hn in
theorem decision_value :
    0 ≤ gain π P W ∧ gain π P W ≤ regret π W ∧
    (gain π P W = 0 ↔ ∀ y, agree (evidence π P) (after π P W) y) := by
  have he := evidence_nn π P hp hP
  have hr (z) : 0 ≤ regret (posterior π P z) W :=
    Finset.sum_nonneg fun y _ => (row_test _ (fun i => div_nonneg
      (mul_nonneg (hp i) (hP i z)) (he z)) W y).1
  refine ⟨?_,sub_le_self _ (Finset.sum_nonneg fun z _ => mul_nonneg (he z) (hr z)),?_⟩
  · rw [gain_identity π P hp hP hn]
    exact Finset.sum_nonneg fun y _ => (row_test _ he _ y).1
  · rw [gain_identity π P hp hP hn]
    exact zero_iff _ he _

end Acquisition
end
end RenewalQEC.Methods
