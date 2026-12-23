import RenewalQEC.GRewardMean

/-! # Theorem S11. Exact KL identity at the random stopping time -/
namespace RenewalQEC.Sequential.Transcript
noncomputable section
open Filter Topology Real MeasureTheory InformationTheory
open scoped ENNReal Classical

variable {S Z A : Type*} [MeasurableSpace S] [MeasurableSpace Z] [Fintype A]

variable {P Q : A → Measure Z} {μ ν : Measure S}
variable (T : Plan S Z A)


theorem log_product {x : S} (h : (stoppedWeight T P Q x).toReal ≠ 0) :
    log (stoppedWeight T P Q x).toReal = earned T (fun a => llr (P a) (Q a)) x := by
  simp only [stoppedWeight,weight,ENNReal.toReal_prod] at h ⊢
  rw [Real.log_prod (Finset.prod_ne_zero_iff.mp h)]
  simp only [earned,visits,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨a,ha⟩ := (T.live i x).mp (Finset.mem_range.mp hi)
  rw [step_take T ha,Finset.sum_eq_single a,if_pos ha]
  · rfl
  · exact fun b _ hb => if_neg fun he => hb (T.unique he ha)
  · simp

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem stopped_log (h : ∀ n, Prefix T P Q μ ν n) :
    μ ≪ ν ∧ llr μ ν =ᵐ[μ] earned T (fun a => llr (P a) (Q a)) := by
  obtain ⟨ha,hd⟩ := derivative T h
  refine ⟨ha,?_⟩
  filter_upwards [hd,exp_llr_of_ac μ ν ha] with x hx he
  have hp : 0 < (stoppedWeight T P Q x).toReal := by
    rw [← hx,← he]
    exact exp_pos _
  rw [llr,hx,log_product T hp.ne']

variable [∀ a, IsProbabilityMeasure (P a)] [∀ a, IsProbabilityMeasure (Q a)]

def Shared (μ ν : Measure S) := ∀ f : S → ℝ≥0∞, Measurable f →
    (∫⁻ x, f (T.past 0 x) ∂ν) = ∫⁻ x, f (T.past 0 x) ∂μ

theorem identity (seed : Shared T μ ν) (p : Draws T μ P) (q : Draws T ν Q)
    (ac : ∀ a, P a ≪ Q a) (hi : ∀ a, Integrable (llr (P a) (Q a)) (P a))
    (hc : ∀ a, counts T μ a ≠ ∞) :
    μ ≪ ν ∧ Integrable (llr μ ν) μ ∧ klDiv μ ν ≠ ∞ ∧
    llr μ ν =ᵐ[μ] earned T (fun a => llr (P a) (Q a)) ∧
    (klDiv μ ν).toReal = ∫ x, llr μ ν x ∂μ ∧
    (∫ x, llr μ ν x ∂μ) = ∑ a, (counts T μ a).toReal * (klDiv (P a) (Q a)).toReal := by
  obtain ⟨ha,he⟩ := stopped_log T (prefixes T p q ac seed)
  obtain ⟨hu,hs⟩ := mean_reward T p hc (fun a => measurable_llr (P a) (Q a)) hi
  have hl := hu.congr he.symm
  refine ⟨ha,hl,klDiv_ne_top ha hl,he,toReal_klDiv_of_measure_eq ha (by simp),?_⟩
  rw [integral_congr_ae he,hs]
  exact Finset.sum_congr rfl fun a _ =>
    congrArg _ (toReal_klDiv_of_measure_eq (ac a) (by simp)).symm

end
end RenewalQEC.Sequential.Transcript
