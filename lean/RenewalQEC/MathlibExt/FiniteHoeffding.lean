import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# Finite-Sample Hoeffding Concentration & Simultaneous Moment Bounds

Reusable measure-theoretic wrapper around Mathlib's `ProbabilityTheory.HasSubgaussianMGF`
and `hasSubgaussianMGF_of_mem_Icc` for `[-1, 1]`-valued independent random variables:
* `hoeffding_mean_ge_le` & `hoeffding_mean_abs_gt_le`: one-sided and two-sided Hoeffding
  inequalities for empirical averages of `N ≥ 1` independent `[-1, 1]`-valued observations.
* `hoeffding_simultaneous_moments`: simultaneous `1 - α` confidence box across `J ≥ 1`
  empirical sign moments at radius `ε_N = √(2 log (2 J / α) / N)`.
* `hoeffding_midpoint_misclassification`: one-sided misclassification bound `exp(-N Δ² / 8)`
  for classifying two separated means `μ_A < μ_B` at their midpoint `(μ_A + μ_B) / 2`.
-/

namespace RenewalQEC

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal

/-- A `[-1, 1]`-valued random variable centered at its expectation has sub-Gaussian MGF
with variance proxy `1` (Hoeffding's lemma). -/
lemma hasSubgaussianMGF_centered_of_mem_Icc_neg_one_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hmeas : AEMeasurable X μ)
    (hbdd : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (-1 : ℝ) 1) :
    HasSubgaussianMGF (fun ω => X ω - μ[X]) 1 μ := by
  have h := hasSubgaussianMGF_of_mem_Icc hmeas hbdd
  have hc : (‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 = (1 : ℝ≥0) := by
    ext
    norm_num
  rwa [hc] at h

/-- **One-sided Hoeffding inequality** for the empirical average of `N ≥ 1` independent
`[-1, 1]`-valued random variables with common expectation `m`. -/
theorem hoeffding_mean_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → ℝ}
    (hindep : iIndepFun X μ)
    (hmeas : ∀ i, AEMeasurable (X i) μ)
    (hbdd : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-1 : ℝ) 1)
    {m : ℝ} (hmean : ∀ i, μ[X i] = m)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ((∑ i : Fin N, X i ω) / (N : ℝ)) - m} ≤
      Real.exp (- (N : ℝ) * ε ^ 2 / 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let Y : Fin N → Ω → ℝ := fun i ω => X i ω - m
  have hindepY : iIndepFun Y μ :=
    hindep.comp (fun _ x => x - m) (fun _ => measurable_id.sub measurable_const)
  have hsubG : ∀ i ∈ (Finset.univ : Finset (Fin N)), HasSubgaussianMGF (Y i) 1 μ := by
    intro i _
    have h := hasSubgaussianMGF_centered_of_mem_Icc_neg_one_one (hmeas i) (hbdd i)
    rwa [hmean i] at h
  have hbound :=
    HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindepY hsubG
      (ε := (N : ℝ) * ε) (mul_nonneg (le_of_lt hNpos) hε)
  have hset : {ω | ε ≤ ((∑ i : Fin N, X i ω) / (N : ℝ)) - m} =
      {ω | (N : ℝ) * ε ≤ ∑ i : Fin N, Y i ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    constructor
    · intro h
      have h' := mul_le_mul_of_nonneg_left h (le_of_lt hNpos)
      have hdiv : (N : ℝ) * ((∑ i : Fin N, X i ω) / (N : ℝ) - m) =
          (∑ i : Fin N, X i ω) - (N : ℝ) * m := by
        field_simp [ne_of_gt hNpos]
      linarith
    · intro h
      rw [le_sub_iff_add_le, le_div_iff₀ hNpos]
      linarith
  rw [hset]
  refine hbound.trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    NNReal.coe_natCast]
  congr 1
  field_simp [ne_of_gt hNpos]

/-- **Two-sided Hoeffding inequality** for the empirical average of `N ≥ 1` independent
`[-1, 1]`-valued random variables with common expectation `m`. -/
theorem hoeffding_mean_abs_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → ℝ}
    (hindep : iIndepFun X μ)
    (hmeas : ∀ i, AEMeasurable (X i) μ)
    (hbdd : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-1 : ℝ) 1)
    {m : ℝ} (hmean : ∀ i, μ[X i] = m)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε < |((∑ i : Fin N, X i ω) / (N : ℝ)) - m|} ≤
      2 * Real.exp (- (N : ℝ) * ε ^ 2 / 2) := by
  have hpos := hoeffding_mean_ge_le hN hindep hmeas hbdd hmean hε
  have hneg : μ.real {ω | ε ≤ -(((∑ i : Fin N, X i ω) / (N : ℝ)) - m)} ≤
      Real.exp (- (N : ℝ) * ε ^ 2 / 2) := by
    have hindep' : iIndepFun (fun i ω => -X i ω) μ :=
      hindep.comp (fun _ x => -x) (fun _ => measurable_neg)
    have hmeas' : ∀ i, AEMeasurable (fun ω => -X i ω) μ := fun i => (hmeas i).neg
    have hbdd' : ∀ i, ∀ᵐ ω ∂μ, -X i ω ∈ Set.Icc (-1 : ℝ) 1 := by
      intro i
      filter_upwards [hbdd i] with ω ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    have hmean' : ∀ i, μ[fun ω => -X i ω] = -m := by
      intro i
      rw [integral_neg, hmean i]
    have h := hoeffding_mean_ge_le hN hindep' hmeas' hbdd' hmean' hε
    refine h.trans_eq' ?_
    congr 1
    ext ω
    simp only [Set.mem_setOf_eq, Finset.sum_neg_distrib, neg_div]
    ring_nf
  have hsub : {ω | ε < |((∑ i : Fin N, X i ω) / (N : ℝ)) - m|} ⊆
      {ω | ε ≤ ((∑ i : Fin N, X i ω) / (N : ℝ)) - m} ∪
      {ω | ε ≤ -(((∑ i : Fin N, X i ω) / (N : ℝ)) - m)} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, Set.mem_union] at hω ⊢
    rcases lt_or_ge (((∑ i : Fin N, X i ω) / (N : ℝ)) - m) 0 with hlt | hge
    · right; rw [abs_of_neg hlt] at hω; linarith
    · left; rw [abs_of_nonneg hge] at hω; linarith
  calc μ.real {ω | ε < |((∑ i : Fin N, X i ω) / (N : ℝ)) - m|}
      ≤ μ.real ({ω | ε ≤ ((∑ i : Fin N, X i ω) / (N : ℝ)) - m} ∪
          {ω | ε ≤ -(((∑ i : Fin N, X i ω) / (N : ℝ)) - m)}) :=
        measureReal_mono hsub
    _ ≤ μ.real {ω | ε ≤ ((∑ i : Fin N, X i ω) / (N : ℝ)) - m} +
          μ.real {ω | ε ≤ -(((∑ i : Fin N, X i ω) / (N : ℝ)) - m)} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (- (N : ℝ) * ε ^ 2 / 2) + Real.exp (- (N : ℝ) * ε ^ 2 / 2) :=
        add_le_add hpos hneg
    _ = 2 * Real.exp (- (N : ℝ) * ε ^ 2 / 2) := by ring

/-- Hoeffding radius `ε_N = √(2 log (2 J / α) / N)` for `J` simultaneous two-sided moments
at significance level `α`. -/
noncomputable def hoeffdingRadius (J N : ℕ) (α : ℝ) : ℝ :=
  Real.sqrt (2 * Real.log (2 * (J : ℝ) / α) / (N : ℝ))

lemma hoeffdingRadius_nonneg (J N : ℕ) (α : ℝ) : 0 ≤ hoeffdingRadius J N α :=
  Real.sqrt_nonneg _

lemma two_mul_exp_hoeffdingRadius {J N : ℕ} (hJ : 0 < J) (hN : 0 < N)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    2 * Real.exp (- (N : ℝ) * (hoeffdingRadius J N α) ^ 2 / 2) = α / (J : ℝ) := by
  have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hratio_ge : (1 : ℝ) ≤ 2 * (J : ℝ) / α := by
    rw [le_div_iff₀ hα0]
    have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    linarith
  have hlog_nn : 0 ≤ Real.log (2 * (J : ℝ) / α) := Real.log_nonneg hratio_ge
  have harg_nn : 0 ≤ 2 * Real.log (2 * (J : ℝ) / α) / (N : ℝ) := by positivity
  rw [hoeffdingRadius, Real.sq_sqrt harg_nn]
  have hsimp : - (N : ℝ) * (2 * Real.log (2 * (J : ℝ) / α) / (N : ℝ)) / 2 =
      - Real.log (2 * (J : ℝ) / α) := by
    field_simp [ne_of_gt hNpos]
  rw [hsimp, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp [ne_of_gt hJpos, ne_of_gt hα0]

/-- **Simultaneous Hoeffding Union Bound**: for `J ≥ 1` moments each averaged over `N ≥ 1`
independent `[-1, 1]`-valued shots, the bad event that at least one empirical moment deviates
from its expectation by more than `ε_N = √(2 log (2 J / α) / N)` has probability at most `α`,
and the simultaneous good event has probability at least `1 - α`. -/
theorem hoeffding_simultaneous_moments
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J N : ℕ} (hJ : 0 < J) (hN : 0 < N)
    {X : Fin J → Fin N → Ω → ℝ}
    (hindep : ∀ j, iIndepFun (X j) μ)
    (hmeas : ∀ j i, Measurable (X j i))
    (hbdd : ∀ j i, ∀ᵐ ω ∂μ, X j i ω ∈ Set.Icc (-1 : ℝ) 1)
    {m : Fin J → ℝ} (hmean : ∀ j i, μ[X j i] = m j)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    1 - α ≤
      μ.real {ω | ∀ j : Fin J,
        |((∑ i : Fin N, X j i ω) / (N : ℝ)) - m j| ≤ hoeffdingRadius J N α} := by
  let ε := hoeffdingRadius J N α
  let good : Set Ω :=
    {ω | ∀ j : Fin J, |((∑ i : Fin N, X j i ω) / (N : ℝ)) - m j| ≤ ε}
  let bad : Fin J → Set Ω :=
    fun j => {ω | ε < |((∑ i : Fin N, X j i ω) / (N : ℝ)) - m j|}
  have hbad_meas : ∀ j, MeasurableSet (bad j) := by
    intro j
    have havg : Measurable (fun ω => |((∑ i : Fin N, X j i ω) / (N : ℝ)) - m j|) := by
      have hsum : Measurable (fun ω => ∑ i : Fin N, X j i ω) :=
        Finset.measurable_sum Finset.univ fun i _ => hmeas j i
      exact ((hsum.div_const (N : ℝ)).sub_const (m j)).abs
    exact measurableSet_lt measurable_const havg
  have hcomp : goodᶜ = ⋃ j : Fin J, bad j := by
    ext ω
    simp [good, bad]
  have hgood_meas : MeasurableSet good := by
    rw [← MeasurableSet.compl_iff, hcomp]
    exact MeasurableSet.iUnion hbad_meas
  have hbad_bound : μ.real goodᶜ ≤ α := by
    rw [hcomp]
    calc μ.real (⋃ j : Fin J, bad j)
        = μ.real (⋃ j ∈ (Finset.univ : Finset (Fin J)), bad j) := by simp
      _ ≤ ∑ j : Fin J, μ.real (bad j) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _j : Fin J, (2 * Real.exp (- (N : ℝ) * ε ^ 2 / 2)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact hoeffding_mean_abs_gt_le hN (hindep j) (fun i => (hmeas j i).aemeasurable)
            (hbdd j) (hmean j) (hoeffdingRadius_nonneg J N α)
      _ = (J : ℝ) * (α / (J : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            two_mul_exp_hoeffdingRadius hJ hN hα0 hα1]
      _ = α := by
          have hJne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hJ)
          field_simp [hJne]
  have hadd : μ.real good + μ.real goodᶜ = 1 := by
    have h := measureReal_add_measureReal_compl (μ := μ) hgood_meas
    simpa [probReal_univ] using h
  linarith

/-- **One-sided midpoint misclassification bound** (SI Section B.1):
if `μ_A < μ_B` with separation `Δ = μ_B - μ_A > 0` and midpoint `mid = (μ_A + μ_B) / 2`, then
under `N ≥ 1` independent `[-1, 1]`-valued shots with mean `μ_A`, the probability of exceeding
`mid` is at most `exp(-N Δ² / 8)` (and symmetrically for mean `μ_B` falling below `mid`). -/
theorem hoeffding_midpoint_misclassification_upper
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) {Y : Fin N → Ω → ℝ}
    (hindep : iIndepFun Y μ)
    (hmeas : ∀ i, AEMeasurable (Y i) μ)
    (hbdd : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (-1 : ℝ) 1)
    {mA mB : ℝ} (hAB : mA < mB) (hmean : ∀ i, μ[Y i] = mA) :
    μ.real {ω | (mA + mB) / 2 ≤ (∑ i : Fin N, Y i ω) / (N : ℝ)} ≤
      Real.exp (- (N : ℝ) * (mB - mA) ^ 2 / 8) := by
  have hε : 0 ≤ (mB - mA) / 2 := by linarith
  have h := hoeffding_mean_ge_le hN hindep hmeas hbdd hmean hε
  have hset : {ω | (mA + mB) / 2 ≤ (∑ i : Fin N, Y i ω) / (N : ℝ)} =
      {ω | (mB - mA) / 2 ≤ (∑ i : Fin N, Y i ω) / (N : ℝ) - mA} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    constructor <;> intro hω <;> linarith
  have hexp : Real.exp (- (N : ℝ) * ((mB - mA) / 2) ^ 2 / 2) =
      Real.exp (- (N : ℝ) * (mB - mA) ^ 2 / 8) := by
    congr 1; ring
  rw [hset, ← hexp]
  exact h

theorem hoeffding_midpoint_misclassification_lower
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) {Y : Fin N → Ω → ℝ}
    (hindep : iIndepFun Y μ)
    (hmeas : ∀ i, AEMeasurable (Y i) μ)
    (hbdd : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (-1 : ℝ) 1)
    {mA mB : ℝ} (hAB : mA < mB) (hmean : ∀ i, μ[Y i] = mB) :
    μ.real {ω | (∑ i : Fin N, Y i ω) / (N : ℝ) ≤ (mA + mB) / 2} ≤
      Real.exp (- (N : ℝ) * (mB - mA) ^ 2 / 8) := by
  have hindep' : iIndepFun (fun i ω => -Y i ω) μ :=
    hindep.comp (fun _ x => -x) (fun _ => measurable_neg)
  have hmeas' : ∀ i, AEMeasurable (fun ω => -Y i ω) μ := fun i => (hmeas i).neg
  have hbdd' : ∀ i, ∀ᵐ ω ∂μ, -Y i ω ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i
    filter_upwards [hbdd i] with ω ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hmean' : ∀ i, μ[fun ω => -Y i ω] = -mB := by
    intro i
    rw [integral_neg, hmean i]
  have h := hoeffding_midpoint_misclassification_upper hN hindep' hmeas' hbdd'
    (mA := -mB) (mB := -mA) (by linarith) hmean'
  have hset : {ω | (∑ i : Fin N, Y i ω) / (N : ℝ) ≤ (mA + mB) / 2} =
      {ω | (-mB + -mA) / 2 ≤ (∑ i : Fin N, -Y i ω) / (N : ℝ)} := by
    ext ω
    simp only [Set.mem_setOf_eq, Finset.sum_neg_distrib, neg_div]
    constructor <;> intro hω <;> linarith
  have hexp : Real.exp (- (N : ℝ) * (-mA - -mB) ^ 2 / 8) =
      Real.exp (- (N : ℝ) * (mB - mA) ^ 2 / 8) := by
    congr 1; ring
  rw [hset, ← hexp]
  exact h

end RenewalQEC
