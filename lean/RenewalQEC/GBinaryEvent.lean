import RenewalQEC.GTranscriptKL

/-! # C.4. Binary data processing on a measurable transcript -/
namespace RenewalQEC.Sequential.Transcript
noncomputable section
open Filter Topology Real MeasureTheory InformationTheory
open scoped ENNReal Classical

variable {S Z A : Type*} [MeasurableSpace S] [MeasurableSpace Z] [Fintype A]

variable {P Q : A → Measure Z} {μ ν : Measure S}

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem one_event (ha : μ ≪ ν) (hi : Integrable (llr μ ν) μ)
    (E : Set S) {r : ℝ} (hr : 0 < r) :
    μ.real E * (log r + 1) - r * ν.real E ≤ ∫ x in E, llr μ ν x ∂μ := by
  have hx : IntegrableOn (fun x => (ν.rnDeriv μ x).toReal) E μ :=
    Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ _)
  have h := integral_mono_ae (μ := μ.restrict E)
    ((integrable_const (log r + 1)).sub (hx.const_mul r)) hi.integrableOn
    (by
      filter_upwards [ae_restrict_of_ae (exp_neg_llr ha)] with x he
      have hu := constant_test hr (exp_pos (-llr μ ν x))
      change exp (-llr μ ν x) = (ν.rnDeriv μ x).toReal at he
      change log r + 1 - r * (ν.rnDeriv μ x).toReal ≤ llr μ ν x
      rw [log_exp,he,mul_comm (ν.rnDeriv μ x).toReal] at hu
      linarith)
  simp only [Pi.sub_apply] at h
  rw [integral_sub (integrable_const _) (hx.const_mul r),setIntegral_const,smul_eq_mul,
    integral_const_mul] at h
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (Measure.setIntegral_toReal_rnDeriv_le (measure_ne_top ν E)) hr.le) _) h

theorem test_event (ha : μ ≪ ν) (hi : Integrable (llr μ ν) μ)
    {E : Set S} (hm : MeasurableSet E) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    payoff r s 1 (μ.real E) (ν.real E) ≤ (klDiv μ ν).toReal := by
  have h := add_le_add (one_event ha hi E hr) (one_event ha hi Eᶜ hs)
  rw [integral_add_compl hm hi,probReal_compl_eq_one_sub hm,probReal_compl_eq_one_sub hm] at h
  rw [toReal_klDiv_of_measure_eq ha (by simp),payoff,log_one]
  linarith only [h]

theorem binary_event (ha : μ ≪ ν) (hi : Integrable (llr μ ν) μ)
    {E : Set S} (hm : MeasurableSet E) {p q : ℝ}
    (hq : 0 < q) (hg : q < p) (hp : p < 1) (hu : p ≤ μ.real E) (hv : ν.real E ≤ q) :
    binaryKL p q ≤ (klDiv μ ν).toReal := by
  obtain ⟨hr,hs,hrs,_⟩ := test_ratios hq hg hp
  exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hu)
    (sub_nonneg.mpr (log_le_log hs hrs.le)))).trans
      ((binary_test hq hg hp hv).trans (test_event ha hi hm hr hs))

end
end RenewalQEC.Sequential.Transcript
