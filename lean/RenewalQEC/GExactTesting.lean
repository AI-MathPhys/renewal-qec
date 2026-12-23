import RenewalQEC.GDecisionCost

/-! # C.4. The intermediate binary divergence at the actual event probabilities -/
namespace RenewalQEC.Sequential.Transcript
noncomputable section
open MeasureTheory InformationTheory Real

variable {S : Type*} [MeasurableSpace S] {μ ν : Measure S}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem prob_bound {E : Set S} (ha : μ ≪ ν) (hi : Integrable (llr μ ν) μ)
    (hm : MeasurableSet E) (hg : ν.real E < μ.real E) :
    0 < ν.real E ∧ binaryKL (μ.real E) (ν.real E) ≤ (klDiv μ ν).toReal := by
  have hv : 0 < ν.real E := by
    by_contra! h
    have hn : ν E = 0 := (measureReal_eq_zero_iff (measure_ne_top ν _)).mp
      (le_antisymm h measureReal_nonneg)
    have hz : μ.real E = 0 := (measureReal_eq_zero_iff (measure_ne_top μ _)).mpr (ha hn)
    exact (not_lt_of_ge measureReal_nonneg) (hg.trans_eq hz)
  refine ⟨hv,?_⟩
  have hu : μ.real E ≤ 1 := (measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ
  rcases hu.eq_or_lt with he|he
  · have h := one_event ha hi E (one_div_pos.mpr hv)
    have hz : μ Eᶜ = 0 := (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
      (by rw [probReal_compl_eq_one_sub hm,he,sub_self])
    have h0 := integral_add_compl (μ := μ) hm hi
    rw [Measure.restrict_eq_zero.mpr hz,integral_zero_measure,add_zero] at h0
    rw [h0] at h
    rw [binaryKL,he,sub_self,zero_mul,add_zero,one_mul,
      toReal_klDiv_of_measure_eq ha (by simp)]
    rw [he,one_mul,div_mul_cancel₀ _ hv.ne'] at h
    linarith
  exact binary_event ha hi hm hv hg he le_rfl le_rfl

theorem exact_binary {E : Set S} (ha : μ ≪ ν) (hi : Integrable (llr μ ν) μ)
    (hm : MeasurableSet E) {p q : ℝ}
    (hq : 0 < q) (hg : q < p) (hp : p < 1) (hu : p ≤ μ.real E) (hv : ν.real E ≤ q) :
    binaryKL p q ≤ binaryKL (μ.real E) (ν.real E) ∧
      binaryKL (μ.real E) (ν.real E) ≤ (klDiv μ ν).toReal := by
  obtain ⟨hy,hk⟩ := prob_bound ha hi hm (hv.trans_lt (hg.trans_le hu))
  refine ⟨?_,hk⟩
  obtain ⟨hr,hs,hrs,_⟩ := test_ratios hq hg hp
  have ht := (binary_test (x := μ.real E) hq hg hp hv)
  refine (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hu)
    (sub_nonneg.mpr (log_le_log hs hrs.le)))).trans (ht.trans ?_)
  have aux {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hz : 0 < z) :
      x * (log z+1) - y*z ≤ x * log (x/y) := by
    rcases hx.eq_or_lt with h|h
    · rw [← h,zero_mul,zero_mul];exact sub_le_self _ (mul_pos hy hz).le
    have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (by positivity : 0 < z/(x/y))) h.le
    have he : x*(z/(x/y)) = y*z := by field_simp
    rw [log_div hz.ne' (div_pos h hy).ne',mul_sub,mul_sub,he] at hh
    linarith
  have h1 := aux ((hq.trans hg).le.trans hu) hy hr
  have h2 := aux (sub_nonneg.mpr (show μ.real E ≤ 1 from (measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ))
    (sub_pos.mpr (hv.trans_lt (hg.trans hp))) hs
  rw [payoff,binaryKL,log_one]
  linarith only [h1,h2]

end
end RenewalQEC.Sequential.Transcript
