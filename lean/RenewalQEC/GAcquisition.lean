import RenewalQEC.GBinaryEvent

/-! # C.4. The expected cost inequality for general observation laws -/
namespace RenewalQEC.Sequential.Transcript
noncomputable section
open Filter Topology Real MeasureTheory InformationTheory
open scoped ENNReal Classical

variable {S Z A : Type*} [MeasurableSpace S] [MeasurableSpace Z] [Fintype A]

variable {P Q : A → Measure Z} {μ ν : Measure S}
variable (T : Plan S Z A)


variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable [∀ a, IsProbabilityMeasure (P a)] [∀ a, IsProbabilityMeasure (Q a)]

def price (cost : A → ℝ) (x : S) :=
  ∑ a, ((visits T a x).card : ℝ) * cost a

omit [IsProbabilityMeasure μ] in
theorem expected_price (p : Draws T μ P) (hc : ∀ a, counts T μ a ≠ ∞) (cost : A → ℝ) :
    Integrable (price T cost) μ ∧
      (∫ x, price T cost x ∂μ) = ∑ a, (counts T μ a).toReal * cost a := by
  have h := mean_reward T p hc (g := fun a _ => cost a) (fun _ => measurable_const)
    (fun _ => integrable_const _)
  unfold earned at h
  unfold price
  simpa using h

def best [Nonempty A] (P Q : A → Measure Z) (cost : A → ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty fun a => (klDiv (P a) (Q a)).toReal / cost a

theorem price_lower [Nonempty A] (seed : Shared T μ ν) (p : Draws T μ P) (q : Draws T ν Q)
    (ac : ∀ a, P a ≪ Q a) (hi : ∀ a, Integrable (llr (P a) (Q a)) (P a))
    (hc : ∀ a, counts T μ a ≠ ∞) {cost : A → ℝ} (hcost : ∀ a, 0 < cost a)
    {b : ℝ} (hb : 0 < b) (he : b ≤ (klDiv μ ν).toReal) :
    b ≤ ∑ a, (counts T μ a).toReal * (klDiv (P a) (Q a)).toReal ∧
    (∫ x, price T cost x ∂μ) = ∑ a, (counts T μ a).toReal * cost a ∧
    0 < best P Q cost ∧ b / best P Q cost ≤ ∫ x, price T cost x ∂μ := by
  obtain ⟨_,_,_,_,hd,hn⟩ := identity T seed p q ac hi hc
  rw [hd,hn] at he
  have h := (expected_price T p hc cost).2
  rw [h]
  refine ⟨he,rfl,?_⟩
  have hu : b ≤ (∑ a, (counts T μ a).toReal * cost a) * best P Q cost := by
    rw [Finset.sum_mul]
    refine he.trans (Finset.sum_le_sum fun a _ => ?_)
    have hr : (klDiv (P a) (Q a)).toReal / cost a ≤ best P Q cost :=
      Finset.le_sup' (fun a => (klDiv (P a) (Q a)).toReal / cost a) (Finset.mem_univ a)
    rw [mul_assoc,mul_comm (cost a)]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hcost a)).mp hr) ENNReal.toReal_nonneg
  have hf : 0 < best P Q cost := by
    by_contra! h0
    exact (hb.trans_le hu).not_ge (mul_nonpos_of_nonneg_of_nonpos
      (Finset.sum_nonneg fun i _ => mul_nonneg ENNReal.toReal_nonneg (hcost i).le) h0)
  exact ⟨hf,(div_le_iff₀ hf).mpr hu⟩

end
end RenewalQEC.Sequential.Transcript
